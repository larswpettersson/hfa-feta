/* hfa-feta: Fault and Event Tree Analysis (cause-consequence diagrams).
   Requirements: docs/kravunderlag.md. Design principles: hfa-ds/docs/design-principles.md.

   The model is a net, not a chain: a top event with a gate and its inputs (the cause side), and consequences that each
   combine the top event with further inputs through the same gates (the consequence side, mirrored logic). Basic,
   undeveloped and house events live in `events` and are referenced from the trees by id, so a repeated event is the
   same event everywhere and is never counted as independent. The orientation is a view setting, not part of the file. */
(function () {
  "use strict";

  const FORMAT = "hfa-feta";
  const VERSION = 2;
  const MAX_LABEL = 200;
  const HISTORY_STEPS = 100;
  const MAX_REPEATED_EXACT = 16; // exact probability enumerates 2^n states of the repeated events
  const MAX_CUT_SETS = 5000;
  const KINDS = ["basic", "undeveloped", "house"];
  const GATES = ["and", "or"];
  const STATUSES = ["implemented", "partly", "not-implemented", "unknown"];
  const STATUS_TEXT = { implemented: "implemented", partly: "partly implemented", "not-implemented": "not implemented", unknown: "unknown" };
  const STATUS_LETTER = { implemented: "I", partly: "P", "not-implemented": "N", unknown: "?" };
  const STORE = { analysis: "hfa-feta:analysis", theme: "hfa-feta:theme", orientation: "hfa-feta:orientation", views: "hfa-feta:views", sideWidth: "hfa-feta:side-width" };

  /** Design principle 4.15: the file describes its own format. Save writes it first in every file. */
  const formatNote = [
    "hfa-feta analysis file, format version 2 (Fault and Event Tree Analysis, cause-consequence diagram).",
    "`top` is the top event: {id, label, gate, inputs}. `consequences` is a list of {id, label, gate, inputs}; the top event is always an input of every consequence (mirrored logic).",
    "An input is one of: {ref: <event id>} for a basic, undeveloped or house event in `events`; {id, label, gate, inputs, barrier?} for an intermediate event with its gate; {transfer: <id of an intermediate event>} to reuse that event's logic.",
    "gate is \"and\" or \"or\". K-out-of-N gates are not used.",
    "`events` maps an event id to {kind, label, p?, state?}; these leaves are the causes. kind is \"basic\", \"undeveloped\" or \"house\". A house event has state true (occurs) or false.",
    "The same event id may be referenced several times (a repeated event); it is one event, and calculations treat it as such.",
    "p is an optional probability between 0 and 1. Without p on every basic and undeveloped event the analysis is qualitative.",
    "A barrier cannot be a leaf: a failing barrier is an intermediate event whose inputs are the ways it fails (a preventive barrier on the cause side, a reactive one between the top event and a consequence). barrier links it to a barrier in the shared library: {ref, status}; status is \"implemented\", \"partly\", \"not-implemented\" or \"unknown\". Phrase it \"Barrier X fails\". Version 1 had barrier on events; it is dropped when such a file is opened.",
    "Ids: TE for the top event, G<n> for intermediate events, C<n> for consequences, E<n> for events. Every id is unique.",
    "Every label is at most " + MAX_LABEL + " characters.",
  ];

  // ---------------------------------------------------------------- model

  function example() {
    // Causes are leaves; failing barriers are gate events (decision 6): G1 preventive, G2 reactive. E5 is a common cause (repeated).
    return {
      format: FORMAT, version: VERSION, title: "Example",
      top: {
        id: "TE", label: "Top event", gate: "and",
        inputs: [
          { ref: "E1" },
          { ref: "E3" },
          { id: "G1", label: "Barrier X fails", gate: "or", barrier: { ref: "B1", status: "partly" }, inputs: [{ ref: "E2" }, { ref: "E5" }] },
        ],
      },
      consequences: [
        { id: "C1", label: "Consequence 1", gate: "and", inputs: [{ id: "G2", label: "Barrier Y fails", gate: "or", barrier: { ref: "B2", status: "implemented" }, inputs: [{ ref: "E5" }, { ref: "E4" }] }] },
        { id: "C2", label: "Consequence 2", gate: "and", inputs: [] },
      ],
      events: {
        E1: { kind: "basic", label: "Initiating failure", p: 0.01 },
        E2: { kind: "basic", label: "Detector fails", p: 0.1 },
        E3: { kind: "house", label: "Condition present", state: true },
        E4: { kind: "undeveloped", label: "Valve sticks", p: 0.001 },
        E5: { kind: "basic", label: "Power loss", p: 0.05 },
      },
    };
  }

  const isGateNode = (n) => n && Array.isArray(n.inputs);
  const isRef = (n) => n && typeof n.ref === "string";
  const isTransfer = (n) => n && typeof n.transfer === "string";

  /** Every node with its key; keys are "t", "t.0.1" (cause side) and "c0", "c0.1" (consequence side). */
  function allNodes(m) {
    const out = [];
    const visit = (node, key, parent, index, side) => {
      out.push({ node, key, parent, index, side });
      if (isGateNode(node)) node.inputs.forEach((ch, i) => visit(ch, key + "." + i, node, i, side));
    };
    visit(m.top, "t", null, -1, "cause");
    m.consequences.forEach((c, i) => visit(c, "c" + i, null, i, "consequence"));
    return out;
  }
  const findKey = (m, key) => allNodes(m).find((e) => e.key === key) || null;
  const intermediates = (m) => allNodes(m).filter((e) => isGateNode(e.node) && e.key !== "t" && !/^c\d+$/.test(e.key)).map((e) => e.node);

  function occurrences(m) {
    const count = {};
    for (const e of allNodes(m)) if (isRef(e.node)) count[e.node.ref] = (count[e.node.ref] || 0) + 1;
    return count;
  }

  function allIds(m) {
    const ids = new Set(Object.keys(m.events));
    for (const e of allNodes(m)) if (e.node.id) ids.add(e.node.id);
    return ids;
  }
  function nextId(m, prefix) {
    let n = 0;
    for (const id of allIds(m)) { const r = new RegExp("^" + prefix + "(\\d+)$").exec(id); if (r) n = Math.max(n, +r[1]); }
    return prefix + (n + 1);
  }

  function nodeLabel(m, node) {
    if (isRef(node)) return m.events[node.ref]?.label ?? "";
    if (isTransfer(node)) return intermediates(m).find((g) => g.id === node.transfer)?.label ?? node.transfer;
    return node.label;
  }

  /** Remove events no longer referenced and transfers whose target is gone. */
  function tidy(m) {
    const gateIds = new Set(intermediates(m).map((g) => g.id));
    const prune = (n) => { if (isGateNode(n)) { n.inputs = n.inputs.filter((ch) => !isTransfer(ch) || gateIds.has(ch.transfer)); n.inputs.forEach(prune); } };
    prune(m.top); m.consequences.forEach(prune);
    const used = occurrences(m);
    for (const id of Object.keys(m.events)) if (!used[id]) delete m.events[id];
  }

  // ---------------------------------------------------------------- file

  function validate(obj) {
    const errors = [], warnings = [];
    if (!obj || typeof obj !== "object") return { errors: ["The file is not a JSON object."], warnings };
    if (obj.format !== FORMAT) errors.push(`format must be "${FORMAT}".`);
    if (typeof obj.version === "number" && obj.version > VERSION) errors.push(`The file has format version ${obj.version}; this tool reads version ${VERSION}.`);
    if (!isGateNode(obj.top)) errors.push("top must be an event with a gate and inputs.");
    if (!Array.isArray(obj.consequences)) errors.push("consequences must be a list.");
    if (!obj.events || typeof obj.events !== "object" || Array.isArray(obj.events)) errors.push("events must be an object.");
    if (errors.length) return { errors, warnings };
    const ids = new Set();
    const gateIds = new Set();
    const transfers = [];
    const leafLinks = [];
    const long = (where, s) => { if (typeof s === "string" && s.length > MAX_LABEL) warnings.push(`${where}: the label is ${s.length} characters; the limit is ${MAX_LABEL}.`); };
    const visit = (n, where) => {
      if (isRef(n)) { if (!obj.events[n.ref]) errors.push(`${where}: the event ${n.ref} is not in events.`); return; }
      if (isTransfer(n)) { transfers.push([n.transfer, where]); return; }
      if (!isGateNode(n)) { errors.push(`${where}: an input must have ref, transfer or a gate with inputs.`); return; }
      if (typeof n.id !== "string" || !n.id) errors.push(`${where}: an event with a gate needs an id.`);
      else if (ids.has(n.id)) errors.push(`The id ${n.id} is used more than once.`); else ids.add(n.id);
      if (!GATES.includes(n.gate)) errors.push(`${n.id || where}: gate must be "and" or "or".`);
      if (typeof n.label !== "string") errors.push(`${n.id || where}: label must be text.`);
      long(n.id || where, n.label);
      if (n.barrier !== undefined) {
        if (n === obj.top || obj.consequences.includes(n)) errors.push(`${n.id || where}: the top event and the consequences cannot be barriers.`);
        else if (!n.barrier || typeof n.barrier.ref !== "string" || !n.barrier.ref) errors.push(`${n.id || where}: barrier needs a ref.`);
        else if (!STATUSES.includes(n.barrier.status)) errors.push(`${n.id || where}: barrier status must be one of ${STATUSES.join(", ")}.`);
      }
      n.inputs.forEach((ch, i) => visit(ch, `${n.id || where}, input ${i + 1}`));
    };
    visit(obj.top, "top");
    obj.consequences.forEach((c, i) => visit(c, `consequence ${i + 1}`));
    const topLevel = new Set([obj.top.id, ...obj.consequences.map((c) => c.id)]);
    for (const id of ids) if (!topLevel.has(id)) gateIds.add(id);
    for (const [t, where] of transfers) if (!gateIds.has(t)) errors.push(`${where}: the transfer points to ${t}, which is not an intermediate event.`);
    for (const [id, ev] of Object.entries(obj.events)) {
      if (ids.has(id)) errors.push(`The id ${id} is used more than once.`);
      if (!ev || !KINDS.includes(ev.kind)) { errors.push(`${id}: kind must be basic, undeveloped or house.`); continue; }
      if (typeof ev.label !== "string") errors.push(`${id}: label must be text.`);
      long(id, ev.label);
      if (ev.p !== undefined && ev.p !== null && !(typeof ev.p === "number" && ev.p >= 0 && ev.p <= 1)) errors.push(`${id}: p must be a number between 0 and 1.`);
      if (ev.kind === "house" && typeof ev.state !== "boolean") errors.push(`${id}: a house event needs state true or false.`);
      if (ev.barrier !== undefined) {
        // Decision 6: a barrier cannot be a leaf. Version 1 allowed it; such links are dropped when the file is opened.
        if ((obj.version ?? 1) >= 2) errors.push(`${id}: a barrier cannot be a leaf; link the intermediate event for the barrier instead.`);
        else leafLinks.push(id);
      }
    }
    if (!errors.length) { try { expressions(obj); } catch (e) { errors.push(e.message); } }
    if (leafLinks.length) warnings.push(`Format version 1: the barrier links on ${leafLinks.join(", ")} were removed, since a barrier cannot be a leaf. Link the intermediate event for each barrier instead.`);
    return { errors, warnings };
  }

  /** The analysis as saved: the format note first, then the model. */
  function fileObject(m) {
    const { $comment, ...rest } = m; // eslint-disable-line no-unused-vars
    return { $comment: formatNote.slice(), ...rest, format: FORMAT, version: VERSION };
  }
  const serialize = (m) => JSON.stringify(fileObject(m), null, 2);
  const clone = (o) => JSON.parse(JSON.stringify(o));
  function normalise(obj) {
    const m = clone(obj);
    delete m.$comment;
    m.format = FORMAT; m.version = VERSION;
    if (typeof m.title !== "string") m.title = "";
    for (const ev of Object.values(m.events || {})) delete ev.barrier; // version 1 links on leaves (decision 6)
    return m;
  }

  // ---------------------------------------------------------------- logic and numbers

  /** Boolean expressions: {op:"and"|"or", args}, {v:id} or {c:true|false}. Throws on a transfer cycle. */
  function expressions(m) {
    const gates = {};
    const collect = (n) => { if (isGateNode(n)) { if (n.id) gates[n.id] = n; n.inputs.forEach(collect); } };
    collect(m.top); m.consequences.forEach(collect);
    const expr = (n, stack) => {
      if (isRef(n)) {
        const ev = m.events[n.ref];
        return ev.kind === "house" ? { c: !!ev.state } : { v: n.ref };
      }
      if (isTransfer(n)) {
        if (stack.includes(n.transfer)) throw new Error(`The transfer to ${n.transfer} makes a loop.`);
        return expr(gates[n.transfer], stack);
      }
      const s = stack.concat(n.id);
      return simplify({ op: n.gate, args: n.inputs.map((ch) => expr(ch, s)) });
    };
    const top = expr(m.top, []);
    return { top, consequences: m.consequences.map((c) => simplify({ op: c.gate, args: [top, ...c.inputs.map((ch) => expr(ch, [c.id]))] })) };
  }

  function simplify(e) {
    if (!e.op) return e;
    const unit = e.op === "and"; // and: true is neutral, false absorbs; or: the opposite
    const args = [];
    for (const a of e.args.map(simplify)) {
      if ("c" in a) { if (a.c !== unit) return { c: !unit }; continue; }
      if (a.op === e.op) args.push(...a.args); else args.push(a);
    }
    if (!e.args.length) return { c: false, empty: true }; // a gate without inputs is not developed yet
    if (!args.length) return { c: unit };
    return args.length === 1 ? args[0] : { op: e.op, args };
  }

  function countVars(e, out = {}) {
    if (e.v) out[e.v] = (out[e.v] || 0) + 1;
    else if (e.op) e.args.forEach((a) => countVars(a, out));
    return out;
  }

  /** Exact probability; repeated events are conditioned on (Shannon expansion) so they are not counted twice. */
  function probability(e, events) {
    const vars = countVars(e);
    const missing = Object.keys(vars).filter((v) => typeof events[v].p !== "number");
    if (missing.length) return { value: null, missing };
    const repeated = Object.keys(vars).filter((v) => vars[v] > 1);
    if (repeated.length > MAX_REPEATED_EXACT) return { value: null, tooMany: repeated.length };
    const indep = (x, fixed) => {
      if ("c" in x) return x.c ? 1 : 0;
      if (x.v) return x.v in fixed ? fixed[x.v] : events[x.v].p;
      const ps = x.args.map((a) => indep(a, fixed));
      return x.op === "and" ? ps.reduce((a, b) => a * b, 1) : 1 - ps.reduce((a, b) => a * (1 - b), 1);
    };
    let total = 0;
    for (let mask = 0; mask < 1 << repeated.length; mask++) {
      const fixed = {}; let w = 1;
      repeated.forEach((v, i) => { const on = !!(mask & (1 << i)); fixed[v] = on ? 1 : 0; w *= on ? events[v].p : 1 - events[v].p; });
      if (w) total += w * indep(e, fixed);
    }
    return { value: total, missing: [] };
  }

  /** Minimal cut sets (sorted ids per set), or null if there are too many. */
  function cutSets(e) {
    const rec = (x) => {
      if ("c" in x) return x.c ? [[]] : [];
      if (x.v) return [[x.v]];
      const parts = x.args.map(rec);
      if (parts.some((p) => p === null)) return null;
      let sets;
      if (x.op === "or") sets = parts.flat();
      else {
        sets = [[]];
        for (const p of parts) {
          const next = [];
          for (const a of sets) for (const b of p) { next.push([...new Set([...a, ...b])]); if (next.length > MAX_CUT_SETS) return null; }
          sets = minimise(next);
        }
      }
      return minimise(sets);
    };
    return rec(e);
  }
  function minimise(sets) {
    const sorted = sets.map((s) => s.slice().sort()).sort((a, b) => a.length - b.length || a.join().localeCompare(b.join()));
    const out = [];
    for (const s of sorted) if (!out.some((o) => o.every((v) => s.includes(v)))) out.push(s);
    return out;
  }

  // ---------------------------------------------------------------- layout

  // Compact layout (FETA-LAYOUT-1): 16 px between boxes on a level, and between levels only the room the gate and the
  // wires need (GAP + GATE + 2 × 12 px around the bus), i.e. 64 px.
  const NODE_W = 168, NODE_H = 72, GATE = 30, GAP = 10, MARGIN = 32;
  const HALO = 10; // room around each box inside its foreignObject, so the indication and selection shadows are not clipped
  const LEVEL_GAP = GAP + GATE + 24;
  const DIMS = {
    vertical: { L: NODE_H + LEVEL_GAP, slot: NODE_W + 16, ext: NODE_H / 2, rot: 0 },
    horizontal: { L: NODE_W + LEVEL_GAP, slot: NODE_H + 16, ext: NODE_W / 2, rot: 90 },
  };

  function layout(m, orientation) {
    const d = DIMS[orientation];
    const width = (n) => (isGateNode(n) && n.inputs.length ? n.inputs.reduce((s, ch) => s + width(ch), 0) : 1);
    const height = (n) => (isGateNode(n) && n.inputs.length ? 1 + Math.max(...n.inputs.map(height)) : 1);
    const nodes = [], wires = [], gates = [], symbols = [];
    const pt = (b, along) => (orientation === "vertical" ? [b * d.slot, along] : [-along, b * d.slot]);
    const place = (n, key, side, depth, left, along) => {
      const w = width(n);
      const b = left + w / 2;
      nodes.push({ key, node: n, side, b, along, depth });
      if (isGateNode(n) && n.inputs.length) {
        let l = left;
        n.inputs.forEach((ch, i) => { place(ch, key + "." + i, side, depth + 1, l, along + d.L); l += width(ch); });
      }
      return b;
    };
    // Cause side: the top event and its tree, centred on breadth 0.
    place(m.top, "t", "cause", 0, -width(m.top) / 2, 0);
    // Consequence side: every consequence at the outermost level, its inputs inward, and a wire from the top event.
    // The outermost level leaves room for the deepest input tree and keeps every input at least one level from the top.
    const H = 1 + Math.max(1, ...m.consequences.flatMap((c) => c.inputs.map(height)));
    const cw = (c) => 0.5 + c.inputs.reduce((s, ch) => s + width(ch), 0);
    const total = m.consequences.reduce((s, c) => s + cw(c), 0);
    let left = -total / 2;
    const wireBs = [];
    m.consequences.forEach((c, i) => {
      const along = -H * d.L;
      const b = left + cw(c) / 2;
      nodes.push({ key: "c" + i, node: c, side: "consequence", b, along, depth: H });
      wireBs.push({ b: left + 0.25, parent: "c" + i });
      let l = left + 0.5;
      c.inputs.forEach((ch, j) => { place(ch, "c" + i + "." + j, "consequence", H - 1, l, along + d.L); l += width(ch); });
      left += cw(c);
    });
    // Gates and wires
    const byKey = Object.fromEntries(nodes.map((n) => [n.key, n]));
    for (const n of nodes) {
      const hasWire = /^c\d+$/.test(n.key);
      if (!isGateNode(n.node) || (!n.node.inputs.length && !hasWire)) continue;
      const g = n.along + d.ext + GAP + GATE / 2;
      const gIn = g + GATE / 2;
      const bus = gIn + (d.L - 2 * d.ext - GAP - GATE) / 2;
      gates.push({ key: n.key, gate: n.node.gate, at: pt(n.b, g) });
      wires.push([pt(n.b, n.along + d.ext), pt(n.b, g - GATE / 2)]);
      n.node.inputs.forEach((_, i) => {
        const ch = byKey[n.key + "." + i];
        wires.push([pt(n.b, gIn), pt(n.b, bus), pt(ch.b, bus), pt(ch.b, ch.along - d.ext)]);
      });
      if (hasWire) {
        const w = wireBs.find((x) => x.parent === n.key);
        wires.push([pt(n.b, gIn), pt(n.b, bus), pt(w.b, bus), pt(w.b, -d.L / 2)]);
      }
    }
    if (wireBs.length) {
      wires.push([pt(0, -d.ext), pt(0, -d.L / 2)]);
      const bs = wireBs.map((w) => w.b).concat(0);
      wires.push([pt(Math.min(...bs), -d.L / 2), pt(Math.max(...bs), -d.L / 2)]);
    }
    for (const n of nodes) {
      const kind = isRef(n.node) ? m.events[n.node.ref]?.kind : isTransfer(n.node) ? "transfer" : null;
      if (kind) symbols.push({ key: n.key, kind, at: pt(n.b, n.along + d.ext + 12), house: kind === "house" ? m.events[n.node.ref].state : null });
    }
    // Screen coordinates
    const placed = nodes.map((n) => { const [x, y] = pt(n.b, n.along); return { ...n, x, y }; });
    const xs = placed.map((n) => n.x), ys = placed.map((n) => n.y);
    const minX = Math.min(...xs) - NODE_W / 2 - MARGIN, minY = Math.min(...ys) - NODE_H / 2 - MARGIN;
    const maxX = Math.max(...xs) + NODE_W / 2 + MARGIN, maxY = Math.max(...ys) + NODE_H / 2 + MARGIN;
    const off = ([x, y]) => [x - minX, y - minY];
    return {
      width: maxX - minX, height: maxY - minY, rot: d.rot,
      nodes: placed.map((n) => ({ ...n, x: n.x - minX, y: n.y - minY })),
      wires: wires.map((w) => w.map(off)), gates: gates.map((g) => ({ ...g, at: off(g.at) })), symbols: symbols.map((s) => ({ ...s, at: off(s.at) })),
    };
  }

  // ---------------------------------------------------------------- state

  let model;
  let savedText;
  let history = [], future = [];
  let selectedKey = null, indicatedKey = null;
  let anchorKey = null; // where the next arrow starts when the mouse has left the events (5.3)
  let orientation = "vertical";
  let lastLayout = null;
  const $ = (s) => document.querySelector(s);
  const canvas = $("#canvas");

  const store = {
    get(k) { try { return localStorage.getItem(k); } catch (_) { return null; } },
    set(k, v) { try { localStorage.setItem(k, v); } catch (_) { /* private window */ } },
  };

  function persist() { store.set(STORE.analysis, JSON.stringify({ text: serialize(model), saved: savedText })); }

  /** One user action is one undoable step (4.14). */
  function commit(mutate, message) {
    const before = serialize(model);
    const draft = clone(model);
    if (mutate(draft) === false) return false;
    tidy(draft);
    if (serialize(draft) === before) return false;
    history.push(before);
    if (history.length > HISTORY_STEPS) history.shift();
    future = [];
    model = draft;
    persist();
    render();
    if (message) status(message);
    return true;
  }

  function undo() {
    if (!history.length) return status("Nothing to undo");
    future.push(serialize(model));
    model = normalise(JSON.parse(history.pop()));
    keepSelection(); persist(); render(); status("Undo");
  }
  function redo() {
    if (!future.length) return status("Nothing to redo");
    history.push(serialize(model));
    model = normalise(JSON.parse(future.pop()));
    keepSelection(); persist(); render(); status("Redo");
  }
  function keepSelection() {
    if (selectedKey && !findKey(model, selectedKey)) selectedKey = null;
    if (indicatedKey && !findKey(model, indicatedKey)) indicatedKey = null;
  }
  const hasUnsavedChanges = () => serialize(model) !== savedText;

  let statusTimer;
  function status(text, kind) {
    const el = $("#status-message");
    el.textContent = text;
    el.className = "status-message show" + (kind ? " " + kind : "");
    clearTimeout(statusTimer);
    statusTimer = setTimeout(() => el.classList.remove("show"), kind === "warning" ? 5000 : 2500);
  }

  // ---------------------------------------------------------------- rendering

  const esc = (s) => String(s).replace(/[&<>"']/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" }[c]));
  const ICON_LINK = '<svg viewBox="0 0 12 12" aria-hidden="true"><path d="M5 7l2-2M4.2 5.6L3 6.8a1.6 1.6 0 0 0 2.2 2.2l1.2-1.2M7.8 6.4L9 5.2A1.6 1.6 0 0 0 6.8 3L5.6 4.2" fill="none" stroke="currentColor" stroke-width="1.2" stroke-linecap="round"/></svg>';
  const ICON_REPEAT = '<svg viewBox="0 0 12 12" aria-hidden="true"><path d="M2 5a4 4 0 0 1 7-2.2M10 7a4 4 0 0 1-7 2.2M9 1v2H7M3 11V9h2" fill="none" stroke="currentColor" stroke-width="1.2" stroke-linecap="round" stroke-linejoin="round"/></svg>';
  const GATE_PATH = {
    and: "M-13 15 L-13 0 A13 13 0 0 1 13 0 L13 15 Z",
    or: "M-14 15 Q0 7 14 15 Q12 -3 0 -15 Q-12 -3 -14 15 Z",
  };
  const SYMBOL = {
    basic: '<circle r="8"/>',
    undeveloped: '<path d="M0 -9 L9 0 L0 9 L-9 0 Z"/>',
    house: '<path d="M0 -9 L9 -2 L9 8 L-9 8 L-9 -2 Z"/>',
    transfer: '<path d="M0 -9 L9 8 L-9 8 Z"/>',
  };

  function render() {
    const occ = occurrences(model);
    const L = (lastLayout = layout(model, orientation));
    // The gate and the symbol of an event share its indication and selection (5.3), as the paths in STPA do.
    const state = (key) => (key === selectedKey ? " is-selected" : "") + (key === indicatedKey ? " is-indicated" : "");
    const parts = [`<svg class="diagram" xmlns="http://www.w3.org/2000/svg" width="${L.width}" height="${L.height}" role="img" aria-label="Cause-consequence diagram">`,
      // shadow.selected for the gates and symbols: a halo spread 4, blur 2 (as #sel-halo in STPA)
      `<defs><filter id="sel-halo" x="-50%" y="-50%" width="200%" height="200%"><feMorphology in="SourceAlpha" operator="dilate" radius="4" result="spread"/><feGaussianBlur in="spread" stdDeviation="1" result="blur"/><feFlood class="halo-colour" result="colour"/><feComposite in="colour" in2="blur" operator="in" result="halo"/><feMerge><feMergeNode in="halo"/><feMergeNode in="SourceGraphic"/></feMerge></filter></defs>`];
    for (const w of L.wires) parts.push(`<polyline class="wire" points="${w.map((p) => p.join(",")).join(" ")}"/>`);
    for (const g of L.gates) parts.push(`<g class="gate${state(g.key)}" data-for="${g.key}" transform="translate(${g.at[0]},${g.at[1]}) rotate(${L.rot})"><title>${g.gate.toUpperCase()} gate</title><path d="${GATE_PATH[g.gate]}"/></g>`);
    for (const s of L.symbols) {
      const title = { basic: "Basic event", undeveloped: "Undeveloped event", house: "House event: " + (s.house ? "occurs" : "does not occur"), transfer: "Transfer" }[s.kind];
      parts.push(`<g class="symbol${state(s.key)}" data-for="${s.key}" transform="translate(${s.at[0]},${s.at[1]}) rotate(${L.rot})"><title>${title}</title>${SYMBOL[s.kind]}${s.kind === "house" && !s.house ? '<path d="M-9 8 L9 -2" />' : ""}</g>`);
    }
    for (const n of L.nodes) {
      const node = n.node;
      const ev = isRef(node) ? model.events[node.ref] : null;
      const id = isRef(node) ? node.ref : isTransfer(node) ? node.transfer : node.id;
      const cls = ["node-box", n.key === "t" ? "top" : /^c\d+$/.test(n.key) ? "consequence" : isTransfer(node) ? "transfer" : isGateNode(node) ? "intermediate" : ev.kind];
      const bar = isGateNode(node) ? node.barrier : null; // decision 6: only a gate event can be a (failing) barrier
      if (bar) cls.push("barrier", "status-" + bar.status);
      const corners = [`<span class="corner id">${esc(id)}</span>`];
      if (bar) corners.push(`<span class="corner link" data-link="${esc(bar.ref)}" title="Linked to barrier ${esc(bar.ref)} (${STATUS_TEXT[bar.status]}). Click shows the occurrences.">${ICON_LINK}${STATUS_LETTER[bar.status]}</span>`);
      if (isRef(node) && occ[node.ref] > 1) corners.push(`<span class="corner repeat" title="Repeated event: ${occ[node.ref]} occurrences">${ICON_REPEAT}${occ[node.ref]}</span>`);
      const sel = n.key === selectedKey ? " is-selected" : "";
      const ind = n.key === indicatedKey ? " is-indicated" : "";
      parts.push(`<foreignObject class="node${sel}${ind}" data-key="${n.key}" x="${n.x - NODE_W / 2 - HALO}" y="${n.y - NODE_H / 2 - HALO}" width="${NODE_W + 2 * HALO}" height="${NODE_H + 2 * HALO}">`
        + `<div xmlns="http://www.w3.org/1999/xhtml" class="${cls.join(" ")}" title="${esc(nodeLabel(model, node))}"><span class="label">${esc(nodeLabel(model, node)) || "&#160;"}</span>${corners.join("")}</div></foreignObject>`);
    }
    parts.push("</svg>");
    canvas.innerHTML = parts.join("");
    renderProps();
    renderResults();
    document.querySelectorAll("[data-action=orientVertical]").forEach((b) => b.setAttribute("aria-pressed", String(orientation === "vertical")));
    document.querySelectorAll("[data-action=orientHorizontal]").forEach((b) => b.setAttribute("aria-pressed", String(orientation === "horizontal")));
  }

  function fmt(p) {
    if (p === 0) return "0";
    return p < 0.01 ? p.toExponential(2) : p.toPrecision(3);
  }

  function renderResults() {
    const el = $("#results");
    let ex;
    try { ex = expressions(model); } catch (e) { el.innerHTML = `<p>${esc(e.message)}</p>`; return; }
    const rows = [["TE", model.top.label, ex.top], ...model.consequences.map((c, i) => [c.id, c.label, ex.consequences[i]])];
    const results = rows.map(([id, label, e]) => ({ id, label, ...probability(e, model.events) }));
    const missing = [...new Set(results.flatMap((r) => r.missing || []))];
    const quantified = !missing.length;
    const cs = cutSets(ex.top);
    const html = [`<div class="props"><label for="f-title">Title</label><input id="f-title" type="text" maxlength="${MAX_LABEL}" value="${esc(model.title)}"></div>`];
    html.push(`<table><thead><tr><th>Event</th><th>${quantified ? "Probability" : "Qualitative"}</th></tr></thead><tbody>`);
    for (const r of results) html.push(`<tr><td><b>${esc(r.id)}</b> ${esc(r.label)}</td><td class="num">${r.value === null || r.value === undefined ? (r.tooMany ? "too many repeated events" : "–") : fmt(r.value)}</td></tr>`);
    html.push("</tbody></table>");
    if (!quantified) html.push(`<p class="muted small">Qualitative analysis. To quantify, give a probability to ${missing.length === 1 ? "the event" : "the events"} ${missing.map(esc).join(", ")}.</p>`);
    html.push(`<h3 class="small muted" style="margin:4px 0 0">Minimal cut sets of the top event</h3>`);
    if (cs === null) html.push(`<p class="muted small">More than ${MAX_CUT_SETS} cut sets.</p>`);
    else if (!cs.length) html.push(`<p class="muted small">None: the top event cannot occur.</p>`);
    else html.push(`<ol class="cutsets">${cs.slice(0, 50).map((s) => `<li>${s.length ? s.map((v) => `<span class="chip" title="${esc(model.events[v].label)}">${esc(v)}</span>`).join("") : "Always (house events only)"}</li>`).join("")}</ol>${cs.length > 50 ? `<p class="muted small">${cs.length - 50} more.</p>` : ""}`);
    el.innerHTML = html.join("");
    const t = $("#f-title");
    t.addEventListener("change", () => commit((m) => { m.title = t.value; }, "Title changed"));
  }

  /* ---- The tables (design principle 5.9): Events (decision 16), one row per cause in `events`, and Barriers (decision 6),
     one row per intermediate event, which is a failing barrier. The selection is shared with the diagram; each table is
     one Tab stop with an active cell; Enter/F2 or typing edits it. */
  /** The key of the first occurrence of an event in the diagram (in drawing order). */
  const firstKey = (ref) => lastLayout?.nodes.find((n) => isRef(n.node) && n.node.ref === ref)?.key || null;
  const byNumber = (x, y) => x.localeCompare(y, undefined, { numeric: true });
  const EMPTY = '<span class="empty">–</span>';
  const statusSelect = (value) => ({ type: "select", value, options: STATUSES.map((k) => [k, STATUS_TEXT[k]]) });

  function makeTable(spec) {
    const table = $(spec.table), tbody = table.querySelector("tbody"), empty = $(spec.empty);
    const COLS = spec.cols.map((c) => c.name);
    const t = { active: { id: null, col: 1 }, edit: null };
    const selectedId = () => spec.selectedId();
    const ids = () => spec.rows();

    t.render = () => {
      if (t.edit) return; // the table is redrawn when the edit is saved
      const all = ids();
      if (!all.includes(t.active.id)) t.active.id = selectedId() || all[0] || null;
      const sel = selectedId();
      tbody.innerHTML = all.map((id) => `<tr data-ref="${esc(id)}" aria-selected="${id === sel}"${id === sel ? ' class="is-selected"' : ""}>`
        + spec.cols.map((c) => { const title = c.title?.(id) || ""; return `<td data-col="${c.name}"${c.num?.(id) ? ' class="num"' : ""} title="${esc(title)}">${c.text(id)}</td>`; }).join("")
        + "</tr>").join("");
      table.hidden = !all.length;
      empty.hidden = !!all.length;
      markActive();
    };
    function markActive() {
      tbody.querySelectorAll(".is-active").forEach((td) => td.classList.remove("is-active"));
      const td = tbody.querySelector(`tr[data-ref="${t.active.id}"] td[data-col="${COLS[t.active.col]}"]`);
      if (td) { td.classList.add("is-active"); if (document.activeElement === table) td.scrollIntoView?.({ block: "nearest", inline: "nearest" }); }
    }
    /** Shows the diagram's selection in the table without redrawing it. */
    t.sync = () => {
      const sel = selectedId();
      tbody.querySelectorAll("tr").forEach((tr) => {
        const on = tr.dataset.ref === sel;
        tr.classList.toggle("is-selected", on);
        tr.setAttribute("aria-selected", String(on));
        if (on) tr.scrollIntoView?.({ block: "nearest" });
      });
      if (sel) { t.active.id = sel; markActive(); }
    };
    function selectRow(id) {
      t.active.id = id;
      const key = spec.keyOf(id);
      if (key) select(key); else markActive();
    }
    function startEdit(initial) {
      const id = t.active.id, col = COLS[t.active.col];
      if (!id) return;
      const ed = spec.editor(id, col);
      if (typeof ed === "string") return status(ed);
      const td = tbody.querySelector(`tr[data-ref="${id}"] td[data-col="${col}"]`);
      let el;
      if (ed.type === "select") {
        el = document.createElement("select");
        el.innerHTML = ed.options.map(([v, x]) => `<option value="${v}"${v === ed.value ? " selected" : ""}>${x}</option>`).join("");
      } else {
        el = document.createElement("input");
        el.type = "text";
        Object.assign(el, ed.props || {});
        el.value = initial ?? ed.value;
      }
      el.setAttribute("aria-label", `${table.querySelectorAll("th")[t.active.col].textContent} of ${id}`);
      td.classList.add("is-editing");
      td.replaceChildren(el);
      t.edit = { id, col, el };
      el.focus();
      if (el.select && initial === undefined) el.select();
      el.addEventListener("keydown", (e) => {
        e.stopPropagation();
        if (e.key === "Enter") { e.preventDefault(); endEdit(true); }
        else if (e.key === "Escape") { e.preventDefault(); endEdit(false); }
        else if (e.key === "Tab") { e.preventDefault(); if (endEdit(true) !== false) moveCell(e.shiftKey ? -1 : 1, 0, true); }
      });
      el.addEventListener("blur", () => { if (t.edit?.el === el) endEdit(true, false); });
    }
    /** Saves (or cancels) the cell being edited; false if the value was not valid. */
    function endEdit(save, refocus = true) {
      if (!t.edit) return;
      const { id, col, el } = t.edit;
      t.edit = null;
      const ok = save ? spec.save(id, col, el.value) !== false : true;
      t.render();
      if (refocus) table.focus({ preventScroll: true });
      return ok;
    }
    t.endEdit = endEdit;
    /** Moves the active cell; ↑/↓ to another row selects that event (5.9). With wrap, ←/→ go on to the next row. */
    function moveCell(dx, dy, wrap) {
      const all = ids();
      let r = Math.max(0, all.indexOf(t.active.id)), c = t.active.col + dx;
      if (wrap && c >= COLS.length) { c = 1; r++; }
      if (wrap && c < 1) { c = COLS.length - 1; r--; }
      r = Math.min(all.length - 1, Math.max(0, r + dy));
      c = Math.min(COLS.length - 1, Math.max(0, c));
      t.active.col = c;
      if (all[r] !== t.active.id || all[r] !== selectedId()) selectRow(all[r]); else markActive();
    }
    table.addEventListener("mousedown", (e) => {
      const td = e.target.closest("td");
      if (!td || td.classList.contains("is-editing")) return;
      tables.forEach((x) => x.edit && x.endEdit(true, false));
      t.active.col = COLS.indexOf(td.dataset.col);
      selectRow(td.parentElement.dataset.ref);
      e.preventDefault();
      table.focus({ preventScroll: true });
    });
    table.addEventListener("focus", () => { if (!t.active.id) t.render(); markActive(); });
    table.addEventListener("keydown", (e) => {
      if (e.target !== table) return;
      const mod = e.ctrlKey || e.metaKey;
      const arrows = { ArrowLeft: [-1, 0], ArrowRight: [1, 0], ArrowUp: [0, -1], ArrowDown: [0, 1] };
      let handled = true;
      if (arrows[e.key] && !mod && !e.altKey) moveCell(...arrows[e.key]);
      else if (e.key === "Enter" || e.key === "F2") startEdit();
      else if (e.key === "Escape") {
        // 5.9: Esc with no edit goes back to the diagram, with the indication on the selected event.
        canvas.focus({ preventScroll: true });
        if (selectedKey) { indicate(null); indicate(selectedKey); }
      } else if (e.key.length === 1 && !mod && !e.altKey && spec.typing(t.active.id, COLS[t.active.col])) startEdit(e.key);
      else if (e.key === "Delete" || e.key === "Backspace") { /* Delete belongs to the diagram, not to a cell */ }
      else handled = false;
      if (handled) { e.preventDefault(); e.stopPropagation(); }
    });
    return t;
  }

  const selectedHit = () => selectedKey && findKey(model, selectedKey);
  const barrierKey = (id) => lastLayout?.nodes.find((n) => isGateNode(n.node) && n.node.id === id && n.key !== "t" && !/^c\d+$/.test(n.key))?.key || null;
  const gateById = (m, id) => intermediates(m).find((g) => g.id === id);

  const eventsTable = makeTable({
    table: "#events-table", empty: ".events-empty",
    rows: () => Object.keys(model.events).sort(byNumber),
    selectedId: () => { const h = selectedHit(); return h && isRef(h.node) ? h.node.ref : null; },
    keyOf: firstKey,
    cols: [
      { name: "id", text: (id) => esc(id) },
      { name: "label", text: (id) => esc(model.events[id].label) || EMPTY, title: (id) => model.events[id].label },
      { name: "kind", text: (id) => model.events[id].kind },
      { name: "p", num: (id) => model.events[id].kind !== "house", text: (id) => { const ev = model.events[id]; return ev.kind === "house" ? (ev.state ? "yes (on)" : "no (off)") : typeof ev.p === "number" ? String(ev.p) : EMPTY; } },
    ],
    typing: (id, col) => col === "label" || (col === "p" && model.events[id]?.kind !== "house"),
    editor(id, col) {
      const ev = model.events[id];
      if (col === "id") return "The id cannot be changed.";
      if (col === "kind") return { type: "select", value: ev.kind, options: KINDS.map((k) => [k, k]) };
      if (col === "p" && ev.kind === "house") return { type: "select", value: String(!!ev.state), options: [["true", "yes (on)"], ["false", "no (off)"]] };
      if (col === "p") return { type: "text", value: ev.p ?? "", props: { inputMode: "decimal", placeholder: "e.g. 1e-3" } };
      return { type: "text", value: ev.label, props: { maxLength: MAX_LABEL } };
    },
    save(id, col, v) {
      const evOf = (m) => m.events[id];
      if (col === "label") { const key = firstKey(id); if (key) setLabel(key, v); else commit((m) => { evOf(m).label = v.trim(); }, "Text changed"); }
      else if (col === "kind") commit((m) => { const ev = evOf(m); ev.kind = v; if (ev.kind === "house") { ev.state = true; delete ev.p; } else delete ev.state; }, "Kind changed");
      else if (col === "p" && model.events[id].kind === "house") commit((m) => { evOf(m).state = v === "true"; }, "Condition changed");
      else if (col === "p") {
        const t = v.trim().replace(",", ".");
        if (t === "") return commit((m) => { delete evOf(m).p; }, "Probability removed"), true;
        const p = Number(t);
        if (!(p >= 0 && p <= 1)) { status("The probability must be a number between 0 and 1.", "warning"); return false; }
        commit((m) => { evOf(m).p = p; }, "Probability changed");
      }
    },
  });

  const barriersTable = makeTable({
    table: "#barriers-table", empty: ".barriers-empty",
    rows: () => intermediates(model).map((g) => g.id).sort(byNumber),
    selectedId: () => { const h = selectedHit(); return h && isGateNode(h.node) && selectedKey !== "t" && !/^c\d+$/.test(selectedKey) ? h.node.id : null; },
    keyOf: barrierKey,
    cols: [
      { name: "id", text: (id) => esc(id) },
      { name: "label", text: (id) => esc(gateById(model, id).label) || EMPTY, title: (id) => gateById(model, id).label },
      { name: "side", text: (id) => (barrierKey(id)?.startsWith("t") ? "preventive" : "reactive") },
      { name: "barrier", text: (id) => (gateById(model, id).barrier ? esc(gateById(model, id).barrier.ref) : EMPTY) },
      { name: "status", text: (id) => { const b = gateById(model, id).barrier; return b ? STATUS_TEXT[b.status] : EMPTY; }, title: (id) => { const b = gateById(model, id).barrier; return b ? STATUS_TEXT[b.status] : ""; } },
    ],
    typing: (id, col) => col === "label" || col === "barrier",
    editor(id, col) {
      const g = gateById(model, id);
      if (col === "id") return "The id cannot be changed.";
      if (col === "side") return "The side follows from where the barrier is in the diagram.";
      if (col === "status") return g.barrier ? statusSelect(g.barrier.status) : "Link the barrier to the barrier library first.";
      if (col === "barrier") return { type: "text", value: g.barrier?.ref || "", props: { placeholder: "Id in the barrier library" } };
      return { type: "text", value: g.label, props: { maxLength: MAX_LABEL } };
    },
    save(id, col, v) {
      if (col === "label") { const key = barrierKey(id); if (key) setLabel(key, v); }
      else if (col === "barrier") {
        const ref = v.trim();
        commit((m) => { const g = gateById(m, id); if (!ref) delete g.barrier; else g.barrier = { ref, status: g.barrier?.status || "unknown" }; }, ref ? "Linked to barrier " + ref : "Barrier link removed");
      } else if (col === "status") commit((m) => { gateById(m, id).barrier.status = v; }, "Status changed");
    },
  });
  const tables = [eventsTable, barriersTable];
  function renderProps() { tables.forEach((t) => t.render()); }
  function syncTable() { tables.forEach((t) => t.sync()); }

  /** Add existing input… (right click a gate event): an existing event (a repeated event) or a transfer to a gate event. */
  function addExistingInput(key, x, y) {
    closeMenus();
    const node = findKey(model, key).node;
    const pop = document.createElement("div");
    pop.className = "popover";
    pop.setAttribute("role", "menu");
    const events = Object.keys(model.events).sort(byNumber).map((id) => `<button type="button" role="menuitem" data-add="ref:${esc(id)}">${esc(id)} ${esc(model.events[id].label)}</button>`);
    const gates = intermediates(model).filter((g) => g !== node).map((g) => `<button type="button" role="menuitem" data-add="transfer:${esc(g.id)}">Transfer to ${esc(g.id)} ${esc(g.label)}</button>`);
    pop.innerHTML = `<h3>Add an existing event or a transfer to ${esc(node.id)}</h3>` + events.concat(gates).join("");
    pop.addEventListener("click", (e) => {
      const b = e.target.closest("[data-add]"); if (!b) return;
      closeMenus();
      const [type, id] = b.dataset.add.split(/:(.*)/);
      commit((m) => { findKey(m, key).node.inputs.push(type === "ref" ? { ref: id } : { transfer: id }); }, type === "ref" ? `${id} added again; it is the same event` : `Transfer to ${id} added`);
    });
    placeMenu(pop, x, y);
  }

  /* ---- 4.11 drag bar between the diagram and the middle column: drag, or ←/→ when focused; the width is remembered. */
  const sideBar = $("#side-resize");
  const SIDE_MIN = 280;
  const sideMax = () => Math.max(SIDE_MIN, ($(".work").clientWidth || innerWidth) - 16 - 320);
  function setSideWidth(w) {
    const px = Math.round(Math.min(sideMax(), Math.max(SIDE_MIN, w)));
    document.body.style.setProperty("--side-w", px + "px");
    sideBar.setAttribute("aria-valuenow", String(px));
    sideBar.setAttribute("aria-valuemin", String(SIDE_MIN));
    return px;
  }
  let sideWidth = 452, sideDrag = null;
  sideBar.addEventListener("pointerdown", (e) => { sideDrag = { x: e.clientX, w: sideWidth }; sideBar.setPointerCapture?.(e.pointerId); sideBar.classList.add("is-pressed"); e.preventDefault(); });
  sideBar.addEventListener("pointermove", (e) => { if (sideDrag) sideWidth = setSideWidth(sideDrag.w + sideDrag.x - e.clientX); });
  const endSideDrag = () => { if (!sideDrag) return; sideDrag = null; sideBar.classList.remove("is-pressed"); store.set(STORE.sideWidth, sideWidth); };
  sideBar.addEventListener("pointerup", endSideDrag);
  sideBar.addEventListener("pointercancel", endSideDrag);
  sideBar.addEventListener("keydown", (e) => {
    const step = { ArrowLeft: 40, ArrowRight: -40 }[e.key];
    if (step === undefined) return;
    e.preventDefault(); e.stopPropagation();
    sideWidth = setSideWidth(sideWidth + step); store.set(STORE.sideWidth, sideWidth);
  });

  // ---------------------------------------------------------------- commands

  function setLabel(key, text) {
    const hit = findKey(model, key);
    if (!hit || isTransfer(hit.node)) return;
    text = text.replace(/\s*\n\s*/g, " ").trim();
    if (text.length > MAX_LABEL) status(`The text is ${text.length} characters; the limit is ${MAX_LABEL}.`, "warning");
    const n = isRef(hit.node) ? occurrences(model)[hit.node.ref] : 1;
    const changed = commit((m) => {
      const h = findKey(m, key);
      if (isRef(h.node)) m.events[h.node.ref].label = text; else h.node.label = text;
    });
    if (changed && n > 1) status(`The event occurs ${n} times; the new text applies to all of them. Ctrl/⌘+Z undoes it.`, "warning");
  }

  function selectedGateKey() {
    const key = selectedKey || "t";
    const hit = findKey(model, key);
    if (!isGateNode(hit.node)) { status("Select the top event, a gate event or a consequence first."); return null; }
    return key;
  }

  const actions = {
    /** New (4.3): asks, replaces the analysis with the example and clears the AI conversation; Ctrl/⌘+Z undoes it. */
    newAnalysis: async () => {
      if (hasUnsavedChanges()) {
        if (!(await askAboutUnsaved("New replaces the analysis with a small example."))) return;
      } else {
        const answer = await choose({
          title: "New analysis",
          message: "Replace the analysis with a small example that shows the whole structure? Ctrl/⌘+Z undoes it.",
          buttons: [["cancel", "Cancel"], ["new", "New"]],
        });
        if (answer !== "new") return;
      }
      selectedKey = indicatedKey = anchorKey = null;
      commit((m) => { Object.keys(m).forEach((k) => delete m[k]); Object.assign(m, example()); });
      savedText = serialize(model); persist();
      window.FetaAssist?.clear?.();
      status("New analysis: a small example. Ctrl/⌘+Z undoes it.");
    },
    /** Open… (4.4) asks first when there are unsaved changes. */
    importState: async () => {
      if (hasUnsavedChanges() && !(await askAboutUnsaved("Opening a file replaces the analysis."))) return;
      $("#import-state-file").click();
    },
    toggleView: (btn) => setViewOpen(btn.closest(".view"), btn.getAttribute("aria-expanded") !== "true"),
    exportState: () => {
      const text = serialize(model);
      const blob = new Blob([text], { type: "application/json" });
      const a = document.createElement("a");
      a.href = URL.createObjectURL(blob);
      a.download = (model.title || "analysis").trim().replace(/[^\p{L}\p{N}._-]+/gu, "-").replace(/^-+|-+$/g, "").toLowerCase() + ".feta.json";
      document.body.appendChild(a); a.click(); a.remove();
      setTimeout(() => URL.revokeObjectURL(a.href), 1000);
      savedText = text; persist(); status("Saved");
    },
    undo, redo,
    toggleHelp: () => { const d = $("#help-dialog"); d.open ? d.close() : d.showModal(); },
    closeHelp: () => $("#help-dialog").close(),
    toggleTheme: () => setTheme(document.documentElement.dataset.theme === "dark" ? "light" : "dark"),
    orientVertical: () => setOrientation("vertical"),
    orientHorizontal: () => setOrientation("horizontal"),
    addInput: () => {
      const key = selectedGateKey(); if (!key) return;
      let id;
      commit((m) => { id = nextId(m, "E"); m.events[id] = { kind: "basic", label: "New event" }; findKey(m, key).node.inputs.push({ ref: id }); }, "Event added");
      selectedKey = key + "." + (findKey(model, key).node.inputs.length - 1); render(); editNode(selectedKey);
    },
    addGateEvent: () => {
      const key = selectedGateKey(); if (!key) return;
      commit((m) => {
        const g = nextId(m, "G"); const e = nextId(m, "E");
        m.events[e] = { kind: "basic", label: "New event" };
        findKey(m, key).node.inputs.push({ id: g, label: "New gate event", gate: "or", inputs: [{ ref: e }] });
      }, "Gate event added");
      selectedKey = key + "." + (findKey(model, key).node.inputs.length - 1); render(); editNode(selectedKey);
    },
    addConsequence: () => {
      commit((m) => { m.consequences.push({ id: nextId(m, "C"), label: "New consequence", gate: "and", inputs: [] }); }, "Consequence added");
      selectedKey = "c" + (model.consequences.length - 1); render(); editNode(selectedKey);
    },
    toggleGate: () => {
      const key = selectedGateKey(); if (!key) return;
      commit((m) => { const n = findKey(m, key).node; n.gate = n.gate === "and" ? "or" : "and"; }, "Gate changed");
    },
    deleteSelected: () => {
      if (!selectedKey) return status("Select an event first.");
      if (selectedKey === "t") return status("The top event cannot be deleted.");
      const key = selectedKey;
      commit((m) => {
        const h = findKey(m, key);
        if (/^c\d+$/.test(key)) m.consequences.splice(h.index, 1); else h.parent.inputs.splice(h.index, 1);
      }, "Deleted. Ctrl/⌘+Z undoes it.");
      selectedKey = null; indicatedKey = null; anchorKey = null; render();
    },
  };

  function setTheme(theme) {
    document.documentElement.dataset.theme = theme;
    document.querySelectorAll(".theme-toggle").forEach((b) => b.setAttribute("aria-checked", String(theme === "dark")));
    store.set(STORE.theme, theme);
  }
  function setOrientation(o) {
    orientation = o; store.set(STORE.orientation, o); render();
    if (selectedKey) scrollToKey(selectedKey);
  }

  /** A small modal with the given buttons, as in the other tools; resolves to the value of the button pressed ("" on Esc). */
  function choose({ title, message, buttons }) {
    return new Promise((resolve) => {
      const dlg = document.createElement("dialog");
      dlg.className = "confirm-dialog";
      const h = document.createElement("h2");
      h.textContent = title;
      const p = document.createElement("p");
      p.textContent = message;
      const row = document.createElement("div");
      row.className = "confirm-actions";
      buttons.forEach(([value, label]) => {
        const b = document.createElement("button");
        b.type = "button";
        b.className = "action-btn";
        b.value = value;
        b.textContent = label;
        b.addEventListener("click", () => dlg.close(value));
        row.appendChild(b);
      });
      dlg.append(h, p, row);
      dlg.addEventListener("keydown", (e) => e.stopPropagation());
      dlg.addEventListener("click", (e) => e.stopPropagation());
      dlg.addEventListener("close", () => { resolve(dlg.returnValue || ""); dlg.remove(); });
      document.body.appendChild(dlg);
      dlg.showModal();
      row.lastElementChild?.focus();
    });
  }

  /** Unsaved changes: Save (then go on), Don't save (go on) or Cancel. Resolves true to go on. */
  async function askAboutUnsaved(what) {
    const answer = await choose({
      title: "Unsaved changes",
      message: `The analysis has changes that are not saved. ${what}`,
      buttons: [["cancel", "Cancel"], ["discard", "Don't save"], ["save", "Save"]],
    });
    if (answer === "save") actions.exportState();
    return answer === "save" || answer === "discard";
  }

  /** The views Event and Results open and close with ▾ (4.12); the choice is remembered. */
  function setViewOpen(view, open) {
    view.classList.toggle("is-collapsed", !open);
    view.querySelector(".view-toggle").setAttribute("aria-expanded", String(open));
    const closed = [...document.querySelectorAll(".view.is-collapsed")].map((v) => v.dataset.view);
    store.set(STORE.views, JSON.stringify(closed));
  }

  async function openFile(file) {
    let obj;
    try { obj = JSON.parse(await file.text()); } catch (_) { return status("The file is not valid JSON.", "warning"); }
    const { errors, warnings } = validate(obj);
    if (errors.length) return status("The file cannot be opened:\n" + errors.slice(0, 5).join("\n"), "warning");
    model = normalise(obj);
    savedText = serialize(model);
    history = []; future = []; // Open… starts a new history (4.14)
    selectedKey = indicatedKey = anchorKey = null;
    persist(); render();
    status(warnings.length ? warnings.join("\n") : `Opened ${file.name}`, warnings.length ? "warning" : undefined);
  }

  // ---------------------------------------------------------------- interaction

  function scrollToKey(key, flash) {
    const el = canvas.querySelector(`.node[data-key="${key}"]`);
    if (!el) return;
    el.scrollIntoView?.({ block: "nearest", inline: "nearest" });
    if (flash) { el.classList.remove("is-hit"); void el.getBoundingClientRect(); el.classList.add("is-hit"); }
  }
  /** Select without redrawing the diagram. */
  function select(key) {
    selectedKey = key;
    indicate(key);
    mark("is-selected", key);
    syncTable();
    scrollToKey(key);
  }
  /** Puts a state class on one event: its box, its gate and its symbol. */
  function mark(cls, key) {
    canvas.querySelectorAll("." + cls).forEach((e) => e.classList.remove(cls));
    if (key) canvas.querySelectorAll(`.node[data-key="${key}"], [data-for="${key}"]`).forEach((e) => e.classList.add(cls));
  }
  /** The event under the pointer: its box, or its gate or symbol. */
  const keyAt = (t) => t.closest?.(".node")?.dataset.key || t.closest?.("[data-for]")?.dataset.for || null;
  function indicate(key) {
    if (indicatedKey === key) return;
    indicatedKey = key;
    if (key) anchorKey = key;
    mark("is-indicated", key);
  }

  /** Design principle 5.2: the arrows follow the screen. Same row or column first, then nearest; stay at the edge. */
  function move(dx, dy) {
    const nodes = lastLayout.nodes;
    const start = indicatedKey || anchorKey || selectedKey;
    const from = nodes.find((n) => n.key === start) || nodes.find((n) => n.key === "t");
    if (!start || from.key !== start) { indicate(from.key); scrollToKey(from.key); return; }
    const cand = nodes.filter((n) => n !== from && ((n.x - from.x) * dx + (n.y - from.y) * dy) > 1);
    const ahead = (n) => Math.abs(dx ? n.x - from.x : n.y - from.y);
    const side = (n) => Math.abs(dx ? n.y - from.y : n.x - from.x);
    const inLine = cand.filter((n) => side(n) < (dx ? NODE_H : NODE_W));
    const pool = inLine.length ? inLine : cand;
    pool.sort((a, b) => (ahead(a) + 3 * side(a)) - (ahead(b) + 3 * side(b)));
    if (pool[0]) { indicate(pool[0].key); scrollToKey(pool[0].key); }
  }

  let editing = null;
  function editNode(key) {
    const hit = findKey(model, key);
    if (!hit) return;
    if (isTransfer(hit.node)) return status("A transfer shows the text of its gate event; edit that event instead.");
    const n = lastLayout.nodes.find((x) => x.key === key);
    closeEditor(false);
    const ta = document.createElement("textarea");
    ta.className = "node-editor";
    ta.maxLength = MAX_LABEL;
    ta.value = nodeLabel(model, hit.node);
    ta.setAttribute("aria-label", "Text of " + (hit.node.ref || hit.node.id));
    Object.assign(ta.style, { left: n.x - NODE_W / 2 + "px", top: n.y - NODE_H / 2 + "px", width: NODE_W + "px", height: NODE_H + "px" });
    canvas.appendChild(ta);
    editing = { key, ta };
    mark("is-editing", key);
    ta.focus(); ta.select();
    ta.addEventListener("keydown", (e) => {
      // 5.11: Enter (or Ctrl/⌘+Enter) confirms and selects; Esc cancels and leaves the indication, not the selection.
      if (e.key === "Enter" && !e.shiftKey) { e.preventDefault(); closeEditor(true); select(key); }
      else if (e.key === "Escape") { e.preventDefault(); closeEditor(false); clearSelection(); indicate(key); }
      e.stopPropagation();
    });
    ta.addEventListener("blur", () => closeEditor(true));
  }
  function closeEditor(apply) {
    if (!editing) return;
    const { key, ta } = editing;
    editing = null;
    const value = ta.value;
    ta.remove();
    mark("is-editing", null);
    if (apply) setLabel(key, value);
    canvas.focus({ preventScroll: true });
  }

  function clearSelection() {
    if (!selectedKey) return;
    selectedKey = null;
    mark("is-selected", null);
    syncTable();
  }

  function closeMenus() { document.querySelectorAll(".popover, .context-menu").forEach((e) => e.remove()); }

  function linkOccurrences(ref) {
    return lastLayout.nodes.filter((n) => isGateNode(n.node) && n.node.barrier?.ref === ref);
  }
  function showLinks(ref, fromKey, x, y) {
    closeMenus();
    const occ = linkOccurrences(ref);
    const others = occ.filter((n) => n.key !== fromKey);
    if (others.length === 1) { select(others[0].key); scrollToKey(others[0].key, true); return; }
    const pop = document.createElement("div");
    pop.className = "popover";
    pop.setAttribute("role", "menu");
    pop.innerHTML = `<h3>Barrier ${esc(ref)}: ${occ.length} ${occ.length === 1 ? "occurrence" : "occurrences"} here</h3>`
      + occ.map((n) => `<button type="button" role="menuitem" data-go="${n.key}">${esc(n.node.id)} ${esc(nodeLabel(model, n.node))}${n.key === fromKey ? " (this)" : ""}</button>`).join("")
      + `<p class="muted small" style="margin:6px 8px 2px">The link points to the barrier in the shared library, not to a diagram.</p>`;
    placeMenu(pop, x, y);
  }
  function placeMenu(el, x, y) {
    document.body.appendChild(el);
    const r = el.getBoundingClientRect();
    el.style.left = Math.min(x, innerWidth - r.width - 8) + "px";
    el.style.top = Math.min(y, innerHeight - r.height - 8) + "px";
    el.querySelector("button")?.focus();
  }
  function contextMenu(key, x, y) {
    closeMenus();
    const hit = findKey(model, key);
    const bar = isGateNode(hit.node) ? hit.node.barrier : null;
    const menu = document.createElement("div");
    menu.className = "context-menu";
    menu.setAttribute("role", "menu");
    const items = [];
    if (bar) items.push(["Show links", () => showLinks(bar.ref, key, x, y)]);
    if (isGateNode(hit.node)) items.push(["Add input", () => actions.addInput()], ["Add existing input…", () => addExistingInput(key, x, y)], ["Switch AND/OR", () => actions.toggleGate()]);
    if (key !== "t") items.push(["Delete", () => actions.deleteSelected()]);
    menu.innerHTML = items.map(([t], i) => `<button type="button" role="menuitem" data-item="${i}">${t}</button>`).join("");
    menu.addEventListener("click", (e) => { const b = e.target.closest("[data-item]"); if (!b) return; closeMenus(); items[+b.dataset.item][1](); });
    placeMenu(menu, x, y);
  }

  /* 5.11: a click selects the event (the mouse never starts editing) and takes the keys from other fields, such as the
     AI question. It is handled on mousedown, so that an edit in progress is confirmed first even though that redraws. */
  canvas.addEventListener("mousedown", (e) => {
    if (e.button !== 0 || e.target.closest(".node-editor")) return;
    const key = keyAt(e.target);
    const link = e.target.closest(".link")?.dataset.link;
    if (editing) closeEditor(true);
    if (!key) { if (e.target.closest("svg")) clearSelection(); return; }
    select(key); // the default action focuses the canvas, which takes the keys from other fields
    if (link) showLinks(link, key, e.clientX, e.clientY);
    else closeMenus();
  });
  canvas.addEventListener("click", (e) => { if (e.target.closest(".link")) e.stopPropagation(); });
  canvas.addEventListener("contextmenu", (e) => {
    const key = keyAt(e.target);
    if (!key) return;
    e.preventDefault();
    select(key);
    contextMenu(key, e.clientX, e.clientY);
  });
  /* 5.3: one indication for mouse and keys. Only real mouse movement counts (a scroll under a still pointer does not);
     leaving the events puts the indication out but keeps where the next arrow starts. */
  let lastPointer = [NaN, NaN];
  canvas.addEventListener("mousemove", (e) => {
    if (e.clientX === lastPointer[0] && e.clientY === lastPointer[1]) return;
    lastPointer = [e.clientX, e.clientY];
    const key = keyAt(e.target);
    if (key !== indicatedKey) indicate(key);
  });
  canvas.addEventListener("mouseleave", () => { if (indicatedKey) indicate(null); });
  document.addEventListener("click", (e) => {
    const go = e.target.closest("[data-go]");
    if (go) { closeMenus(); select(go.dataset.go); scrollToKey(go.dataset.go, true); return; }
    if (!e.target.closest(".popover, .context-menu")) closeMenus();
    const b = e.target.closest("[data-action]");
    if (b && actions[b.dataset.action]) actions[b.dataset.action](b);
  });
  $("#import-state-file").addEventListener("change", (e) => { const f = e.target.files[0]; e.target.value = ""; if (f) openFile(f); });

  document.addEventListener("keydown", (e) => {
    const mod = e.ctrlKey || e.metaKey;
    const inField = e.target.closest?.("input, textarea, select, [contenteditable]");
    if (mod && e.key.toLowerCase() === "s") { e.preventDefault(); return actions.exportState(); }
    if (mod && e.key.toLowerCase() === "o") { e.preventDefault(); return actions.importState(); }
    if (inField || document.querySelector("dialog[open]")) return;
    if (e.target.closest?.('[role="separator"]') && e.key.startsWith("Arrow")) return; // the drag bars // a field's own undo; dialogs handle their keys
    if (mod && e.key.toLowerCase() === "z") { e.preventDefault(); return e.shiftKey ? redo() : undo(); }
    if (e.ctrlKey && e.key.toLowerCase() === "y") { e.preventDefault(); return redo(); }
    const onButton = e.target.closest?.("button"); // Enter presses the focused button
    if (mod && e.key === "Enter" && !onButton) { e.preventDefault(); if (indicatedKey) select(indicatedKey); return; }
    if (mod || e.altKey) return;
    const menuOpen = document.querySelector(".popover, .context-menu");
    if (menuOpen && (e.key === "ArrowDown" || e.key === "ArrowUp")) {
      e.preventDefault();
      const items = [...menuOpen.querySelectorAll("button")];
      const i = items.indexOf(document.activeElement);
      items[(i + (e.key === "ArrowDown" ? 1 : items.length - 1)) % items.length]?.focus();
      return;
    }
    const arrows = { ArrowLeft: [-1, 0], ArrowRight: [1, 0], ArrowUp: [0, -1], ArrowDown: [0, 1] };
    if (arrows[e.key]) { e.preventDefault(); closeMenus(); return move(...arrows[e.key]); }
    if (e.key === "Escape") { if (document.querySelector(".popover, .context-menu")) closeMenus(); else clearSelection(); return; }
    if ((e.key === "Enter" || e.key === "F2") && !onButton) { e.preventDefault(); const k = indicatedKey || selectedKey; if (k) editNode(k); return; }
    if (e.key === "Delete" || e.key === "Backspace") { e.preventDefault(); return actions.deleteSelected(); }
    if (e.key === "?") return actions.toggleHelp();
    const keys = { i: "addInput", g: "addGateEvent", q: "addConsequence", o: "toggleGate" };
    if (keys[e.key.toLowerCase()]) { e.preventDefault(); actions[keys[e.key.toLowerCase()]](); }
  });

  // ---------------------------------------------------------------- start

  function start() {
    setTheme(store.get(STORE.theme) === "dark" ? "dark" : "light");
    orientation = store.get(STORE.orientation) === "horizontal" ? "horizontal" : "vertical";
    try { for (const v of JSON.parse(store.get(STORE.views) || "[]")) { const el = document.querySelector(`.view[data-view="${v}"]`); if (el) setViewOpen(el, false); } } catch (_) { /* nothing stored */ }
    let restored = null;
    try {
      const s = JSON.parse(store.get(STORE.analysis) || "null");
      if (s && !validate(JSON.parse(s.text)).errors.length) restored = s;
    } catch (_) { /* nothing stored, or not readable */ }
    if (restored) { model = normalise(JSON.parse(restored.text)); savedText = restored.saved ?? serialize(model); }
    else { model = normalise(example()); savedText = serialize(model); }
    render();
    sideWidth = setSideWidth(Number(store.get(STORE.sideWidth)) || 452);
  }

  window.FetaEditor = {
    formatNote,
    getState: () => clone(model),
    replaceState(next) {
      const { errors } = validate(next);
      if (errors.length) throw new Error(errors.join("\n"));
      commit((m) => { Object.keys(m).forEach((k) => delete m[k]); Object.assign(m, normalise(next)); });
    },
    hasUnsavedChanges,
    validate,
    /** The selected event, for the AI panel's scope. */
    getSelection: () => {
      const hit = selectedKey && findKey(model, selectedKey);
      if (!hit) return null;
      const n = hit.node;
      return { key: selectedKey, id: isRef(n) ? n.ref : isTransfer(n) ? n.transfer : n.id, kind: isRef(n) ? model.events[n.ref].kind : isTransfer(n) ? "transfer" : selectedKey === "t" ? "top" : /^c\d+$/.test(selectedKey) ? "consequence" : n.barrier ? "barrier" : "intermediate", label: nodeLabel(model, n), ...(n.barrier ? { barrier: n.barrier } : {}) };
    },
    evaluate: () => {
      const ex = expressions(model);
      return {
        top: { ...probability(ex.top, model.events), cutSets: cutSets(ex.top) },
        consequences: model.consequences.map((c, i) => ({ id: c.id, ...probability(ex.consequences[i], model.events), cutSets: cutSets(ex.consequences[i]) })),
      };
    },
    setOrientation,
    example,
  };

  start();
})();
