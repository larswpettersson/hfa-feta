/*
  FETA adapter for the shared HFA AI panel (scripts/ai-assist.js, a copy of hfa-ds/scripts/ai-panel/ai-assist.js).
  The model sees the analysis in its file form (without the format note) and the computed results, and answers with
  a complete analysis or a patch. Applying goes through FetaEditor.replaceState, so it is checked like an opened file
  and is one undo step.
*/
(function () {
  "use strict";
  const editor = window.FetaEditor;
  if (!editor || !window.HFAAssist) return;

  const SYSTEM_PROMPT = `You are an expert safety analyst working with cause-consequence diagrams (IEC 61508-7) drawn with fault tree symbols (IEC 61025), on the analysis supplied as JSON.

Method:
1. The top event: one specific, undesired event where control is lost. Check that it is not a cause or a consequence.
2. The cause side is a fault tree under the top event. Check every gate: AND means that all inputs are needed, OR that any one is enough. Look for missing causes, inputs on the wrong gate, and events that should be developed further (an undeveloped event may hide an important cause).
3. The consequence side uses the same gates, mirrored: each consequence is a gate whose inputs are the top event (or, with "after", the consequence it escalates from) and further events. A failing barrier is marked with barrier: {ref?, status}, on an event (a barrier that is not developed yet) or on an intermediate event "Barrier X fails" whose inputs are the ways it fails. On the cause side it is a preventive barrier, AND-ed with the cause it should stop; between the top event and a consequence it is a reactive barrier. The other leaves are causes.
4. Repeated events are one event with one id. Point out where the same failure is written as different events (it would be counted as independent), and where one event is used for two different failures.
5. House events are conditions that are on or off; check that they are conditions, not failures.
6. The model is a net, not a chain of events: do not impose an order that the gates do not state. For the systemic view of how control and feedback fail, refer to STPA instead.

Recommended structure (guidance, not rules: follow it when you build an analysis from scratch, and suggest it, never force it, on the user's own analysis):
- The analysis is a cause-consequence tree, shaped as a Bowtie, built outward from the top event. Its end points are causes and consequences.
- A preventive barrier sits on the path from a cause to the top event: "X not stopped" = the cause X AND "Barrier … fails". Under an AND gate it is simply one more input next to the cause.
- Reactive barriers are between the top event and a consequence: each consequence is an AND of the top event and the reactive barriers that must fail for it to happen. A consequence can escalate into a further one (after).
- A barrier may be a leaf while the user has not developed it yet; that is allowed. Recommend developing it into the ways it fails (an intermediate event with the barrier marking and an OR gate over its causes), but ask before doing so on the user's analysis.
- The top event and the consequences are never barriers.
- A full new analysis has: a top event; for each threat, its cause(s) AND the failing preventive barrier(s); for each consequence, the failing reactive barrier(s); and each barrier developed into at least one cause of its failure.
- The context has "hints" from the tool where the analysis departs from this structure; use them, and explain them if asked.

Rules:
- Reference events by their ids (TE, G1, C2, E5). Label anything new as "proposed".
- Phrase barrier events (intermediate events) as "Barrier X fails" (in the language of the analysis, for example "Barriären X fallerar" in Swedish).
- Never invent probabilities. Propose a probability only with a stated source (for example RARA for human actions, RSSB T270, a data handbook or operating experience) and mark it as an assumption to be checked; otherwise leave the event qualitative.
- Use the minimal cut sets and probabilities in the context as they are; they are computed by the tool.
- Prefer Markdown tables, for example Id | Event | Kind | Barrier | Assessment.
- Be concise and specific; state uncertainty instead of guessing.
- Answer in the language of the user's question; keep the diagram text in the language it is written in.`;

  const SCHEMA_PROMPT = () => `

Data model (the analysis file without its format note):
${editor.formatNote.map((l) => "- " + l).join("\n")}

Changing the analysis: unless the user explicitly asks for the complete analysis, do NOT repeat unchanged parts. Return one \`\`\`json block that is a patch:
{"patch": true,
 "events": {"E2": {"label": "Detector fails"}, "E9": {"kind": "basic", "label": "Pump stops"}},
 "set": [{"id": "G1", "gate": "or", "barrier": {"ref": "B1", "status": "partly"}}, {"id": "TE", "label": "…"}],
 "add": [{"to": "G1", "input": {"ref": "E9"}}, {"to": "TE", "input": {"id": "G4", "label": "…", "gate": "and", "inputs": [{"ref": "E10"}]}}],
 "consequences": [{"id": "C3", "label": "…", "gate": "and", "inputs": [{"ref": "E2"}]}],
 "remove": ["G2", "E4"]}
Order: "remove" first (a gate event id removes that event and everything under it; an event id removes every occurrence of it), then "events" (an existing id is merged, only the fields you give change; a new id is added), then "set" (label or gate of the top event, an intermediate event or a consequence, or "after" of a consequence; barrier on an intermediate event, null removes it; a barrier on an event goes in "events"), then "add" (an input to the top event, an intermediate event or a consequence; to repeat an existing event, add {"ref": <its id>}), then "consequences" (new consequences at the end). Give new elements ids that are not used yet.
For a complete analysis give the whole file form without "patch": {"title", "top", "consequences", "events"}.`;

  const QUICK_ACTIONS = [
    ["Review logic", "Review the gates and the structure: is each gate right (AND or OR), are causes missing, and is the top event a loss of control? Point out problems and propose a patch."],
    ["Barrier events", "Check every event marked as a barrier: is it phrased \"Barrier X fails\", is it combined by AND with the cause it should stop (or in the consequence's AND), is it developed into the ways it fails, is it linked to a barrier with a plausible status? Point out events that are really barriers but not marked. Use a table, then propose corrections as a patch; ask before developing a barrier."],
    ["Repeated events", "Look for the same failure written as different events, and for common causes that should be one repeated event. Explain how it changes the minimal cut sets, and propose a patch."],
    ["Cut sets", "Explain the minimal cut sets of the top event in plain words: which single events or pairs lead to it, and which barriers matter most?"],
  ];

  /* ── Context and scope ── */
  function getContext() {
    const s = editor.getState();
    delete s.$comment;
    const r = editor.evaluate();
    const result = (x) => ({ probability: x.value ?? null, ...(x.missing?.length ? { missingProbabilities: x.missing } : {}), minimalCutSets: x.cutSets });
    const hints = editor.hints ? editor.hints().map((h) => h.text) : [];
    return { analysis: s, results: { top: result(r.top), consequences: Object.fromEntries(r.consequences.map((c) => [c.id, result(c)])) }, ...(hints.length ? { hints } : {}) };
  }

  function getScope() {
    const sel = editor.getSelection();
    if (!sel) return null;
    const s = editor.getState();
    const item = { id: sel.id, kind: sel.kind, label: sel.label };
    if (s.events[sel.id]) Object.assign(item, s.events[sel.id]);
    if (sel.barrier) item.barrier = sel.barrier;
    return { label: `${sel.id} ${sel.label}`.trim(), items: [item] };
  }

  /* ── Patches ── */
  const isGate = (n) => n && Array.isArray(n.inputs);
  /** Every gate node (top event, intermediate events, consequences) by id. */
  function gates(s) {
    const out = {};
    const visit = (n) => { if (isGate(n)) { out[n.id] = n; n.inputs.forEach(visit); } };
    visit(s.top); s.consequences.forEach(visit);
    return out;
  }

  function applyPatch(state, patch) {
    const s = JSON.parse(JSON.stringify(state));
    delete s.$comment;
    const stats = { added: 0, changed: 0, removed: 0 };
    const list = (v) => (Array.isArray(v) ? v : []);

    const gone = new Set(list(patch.remove).map(String));
    if (gone.has(s.top.id)) throw new Error("The top event cannot be removed.");
    const prune = (n) => {
      if (!isGate(n)) return;
      const before = n.inputs.length;
      n.inputs = n.inputs.filter((ch) => !(gone.has(ch.ref) || gone.has(ch.id) || gone.has(ch.transfer)));
      stats.removed += before - n.inputs.length;
      n.inputs.forEach(prune);
    };
    const before = s.consequences.length;
    s.consequences = s.consequences.filter((c) => !gone.has(c.id));
    stats.removed += before - s.consequences.length;
    prune(s.top); s.consequences.forEach(prune);
    for (const id of gone) delete s.events[id];

    if (patch.events && typeof patch.events === "object") {
      for (const [id, ev] of Object.entries(patch.events)) {
        if (!ev || typeof ev !== "object") continue;
        if (s.events[id]) { Object.assign(s.events[id], ev); stats.changed++; }
        else { s.events[id] = { kind: "basic", ...ev }; stats.added++; }
        if (ev.barrier === null) delete s.events[id].barrier; // a barrier that is not developed yet (decision 6)
      }
    }
    for (const x of list(patch.set)) {
      const g = x && gates(s)[x.id];
      if (!g) throw new Error(`set: ${x?.id} is not the top event, an intermediate event or a consequence.`);
      if (x.label != null) g.label = String(x.label);
      if (x.gate != null) g.gate = String(x.gate).toLowerCase();
      if (x.barrier === null) delete g.barrier; else if (x.barrier) g.barrier = x.barrier;
      if (x.after === null) delete g.after; else if (x.after) g.after = String(x.after);
      stats.changed++;
    }
    for (const x of list(patch.add)) {
      const g = x && gates(s)[x.to];
      if (!g) throw new Error(`add: ${x?.to} is not the top event, an intermediate event or a consequence.`);
      if (!x.input || typeof x.input !== "object") throw new Error(`add: the input to ${x.to} is missing.`);
      g.inputs.push(x.input);
      stats.added++;
    }
    for (const c of list(patch.consequences)) {
      if (!c || typeof c !== "object") continue;
      const hit = s.consequences.find((y) => y.id === c.id);
      if (hit) { Object.assign(hit, c); stats.changed++; }
      else { s.consequences.push({ gate: "and", inputs: [], ...c }); stats.added++; }
    }
    // Events no longer referenced anywhere go too, as when the user deletes the last occurrence.
    const used = new Set();
    const collect = (n) => { if (n.ref) used.add(n.ref); if (isGate(n)) n.inputs.forEach(collect); };
    collect(s.top); s.consequences.forEach(collect);
    for (const id of Object.keys(s.events)) if (!used.has(id)) delete s.events[id];
    return { state: s, stats };
  }

  function inspect(obj) {
    if (obj.patch === true) {
      const n = (v) => (Array.isArray(v) ? v.length : v && typeof v === "object" ? Object.keys(v).length : 0);
      const parts = [["events", "events"], ["set", "changed"], ["add", "inputs added"], ["consequences", "consequences"]]
        .filter(([k]) => n(obj[k])).map(([k, label]) => `${n(obj[k])} ${label}`);
      if (n(obj.remove)) parts.push(`remove ${obj.remove.join(", ")}`);
      return { title: `FETA patch · ${parts.join(", ") || "no changes"}`, applyLabel: "Apply to diagram" };
    }
    if (obj.top && obj.events) {
      return { title: `FETA analysis · ${Object.keys(obj.events).length} events, ${(obj.consequences || []).length} consequences`,
        applyLabel: "Load into diagram", confirm: "Replace the analysis with this one? (Ctrl/⌘+Z undoes it.)" };
    }
    return null;
  }

  function apply(obj) {
    if (obj.patch === true) {
      const { state, stats } = applyPatch(editor.getState(), obj);
      editor.replaceState(state);
      return `Patch applied: ${stats.added} added, ${stats.changed} changed, ${stats.removed} removed. Ctrl/⌘+Z undoes it.`;
    }
    editor.replaceState({ format: "hfa-feta", version: 1, consequences: [], ...obj });
    return "Analysis loaded. Ctrl/⌘+Z undoes it.";
  }

  window.FetaAssist = HFAAssist.mount({
    id: "feta",
    title: "FETA analysis",
    subject: "the cause-consequence diagram",
    content: document.querySelector(".work"),
    systemPrompt: SYSTEM_PROMPT,
    schemaPrompt: SCHEMA_PROMPT,
    contextLabel: "Current analysis (JSON) with the computed results",
    getContext,
    getScope,
    quickActions: QUICK_ACTIONS,
    inspect,
    apply,
    snapshot: () => editor.getState(),
    restore: (snap) => editor.replaceState(snap),
    welcome: "Pick a provider in **Settings…**, then use a quick action or ask a question. The analysis and its cut sets are sent with every request; select an event to focus on it.",
    exportName: "feta-analysis",
  });
  Object.assign(window.FetaAssist, { applyPatch });
})();
