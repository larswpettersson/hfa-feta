# FETA — Fault and Event Tree Analysis

> **Status:** first version (2026-12-02). Runnable; the file format may change.

FETA draws **cause-consequence diagrams** (IEC 61508-7): a top event, the cause side as a fault tree, and the consequence side built with the same gates, mirrored. It is a deepening of a Bowtie when a bounded part of a system has to be reviewable and, where needed, quantifiable (CSM RA design targets, RARA). The model is a net, not a chain of events: gates describe combinations without an imposed order, and shared barriers and repeated events link the branches.

Requirements: [docs/kravunderlag.md](docs/kravunderlag.md) (Swedish). Design and scenarios: [design-feta.md](https://github.com/larswpettersson/hfa-ds/blob/main/docs/design-feta.md) in hfa-ds.

## The HFA tools

Human Factors Analysis (HFA) tools for safety and human factors work. Each tool is a separate repository and runs in the browser without installation, a server or an account. Nothing leaves the browser unless you export it, and the tools also work in isolated (air-gapped) environments through their single-file offline versions. All tools are under development; file formats may change.

| Tool | What it does | Links |
|---|---|---|
| **HTA** | Hierarchical Task Analysis with Tabular Task Analysis (TTA / HEI fields): a task tree and a linked table, JSON and CSV export. | [Open](https://larswpettersson.github.io/hfa-hta/HTA.html) · [offline file](https://larswpettersson.github.io/hfa-hta/hta_offline.html) · [repository](https://github.com/larswpettersson/hfa-hta) |
| **Bowtie** | Bowtie diagrams: causes, preventive and reactive barriers, top event and consequences, with printing to one A4 page. | [Open](https://larswpettersson.github.io/hfa-bowtie/Bowtie.html) · [offline file](https://larswpettersson.github.io/hfa-bowtie/Bowtie_offline.html) · [repository](https://github.com/larswpettersson/hfa-bowtie) |
| **STPA Workbench** | System-Theoretic Process Analysis: a control-structure diagram built directly in the diagram, tables for losses, hazards, unsafe control actions and safety constraints, and optional AI support. | [Open](https://larswpettersson.github.io/hfa-stpa/workbench/) · [offline file](https://larswpettersson.github.io/hfa-stpa/workbench/stpa_offline.html) · [repository](https://github.com/larswpettersson/hfa-stpa) |
| **RBD (Reliability Block Diagram)** | Reliability block diagrams. Early design stage, not runnable yet. | [repository](https://github.com/larswpettersson/hfa-rbd) |
| **FETA *(this repository)*** | Fault and Event Tree Analysis: cause-consequence diagrams with AND/OR gates, a mirrored consequence side, repeated events, barrier links and optional quantification. | [Open](https://larswpettersson.github.io/hfa-feta/FETA.html) · [offline file](https://larswpettersson.github.io/hfa-feta/FETA_offline.html) · [repository](https://github.com/larswpettersson/hfa-feta) |
| **HFA DS** | The design system: design tokens, the Penpot library, the design principles and the shared automated tests. Contains no runnable application. | [repository](https://github.com/larswpettersson/hfa-ds) · [architecture](https://github.com/larswpettersson/hfa-ds/blob/main/docs/ARCHITECTURE.md) · [design principles](https://github.com/larswpettersson/hfa-ds/blob/main/docs/design-principles.md) |

The AI support in the tools is optional. With a local model (Ollama, LM Studio, LocalAI) no data leaves the computer; a cloud provider (Claude, Gemini, Hugging Face) receives the analysis and any attached image. The full picture is in the [architecture](https://github.com/larswpettersson/hfa-ds/blob/main/docs/ARCHITECTURE.md).

## What it does

- **Gates:** AND, OR and transfer. No K-out-of-N.
- **Events (IEC 61025 symbols):** intermediate events (rectangle with a gate), basic (circle), undeveloped (diamond), house (a condition that is on or off, a switch into a gate) and transfer (triangle).
- **Consequence side:** every consequence is a gate whose inputs are the top event and further events such as "Barrier Y fails". There is no classic event tree and no imposed order.
- **Orientation:** *Vertical* (causes below the top event, consequences above) or *Horizontal* (causes left, consequences right, as in Bowtie). It is a view setting and is not saved in the file. Symbols rotate; text is always horizontal.
- **Corners of an event:** id upper left, barrier link lower left, repeated event lower right (icon and number of occurrences).
- **Barrier links:** an event can link to a barrier in the shared library (`barrier.ref`) and is filled with the barrier's status colour (implemented, partly, not implemented, unknown), with a letter so colour is never the only cue. A click on the link shows the occurrences; right-click gives *Show links*.
- **Repeated events** are one event with one id; a new text applies everywhere, with a warning, and calculations never treat them as independent.
- **Analysis:** minimal cut sets of the top event, and exact probabilities of the top event and each consequence when every basic and undeveloped event has a probability (otherwise the analysis is qualitative).
- **AI panel:** the shared HFA AI panel (*FETA analysis*), with the analysis, its cut sets and the selected event as context, and proposals applied as one undoable step. Event and Results are in a middle column, as the tables in STPA and HTA.
- **URL and key in the link:** the provider can be set up from the address the tool is opened with, e.g. `FETA.html#url=https://<litellm-host>/v1&nyckel=<key>` for a local OpenAI-compatible endpoint (LiteLLM), or `FETA.html#provider=claude&nyckel=<key>` for another provider (`claude`, `gemini`, `hf`, `local`; `key=` works as well as `nyckel=`). The values are saved as if typed in **Settings…** and removed from the address bar at once; a new URL must be approved in a dialog, since the key and the analysis are sent there. Use `#`, not `?`: what follows `#` is never sent to the web server. The link holds the key: treat it like a password.
- **Files:** *New*, *Open…* and *Save* with a JSON file that starts with a `$comment` describing the format. Undo and redo (100 steps), keyboard navigation (arrows, Space, Enter) and a light and dark theme, as in the other HFA tools.

Planned: export to Open-PSA MEF and Mermaid, drag bars between the columns, the barrier library and HFA Hub (STPA unsafe control actions as events, RARA probabilities from HTA), and the Penpot library *HFA Feta*.

## Files

- [`FETA.html`](FETA.html) — the tool; [`scripts/feta-app.js`](scripts/feta-app.js) — its logic
- [`scripts/feta-ai.js`](scripts/feta-ai.js) — the AI panel's configuration; [`scripts/ai-assist.js`](scripts/ai-assist.js) — a copy of the shared panel from hfa-ds (`npm run sync:ai-panel` there; never edited here)
- [`FETA_offline.html`](FETA_offline.html) — one-file version for air-gapped use, built with `node scripts/build/inline-offline.mjs FETA.html FETA_offline.html` in hfa-ds
- [`data/example.feta.json`](data/example.feta.json) — the example that *New* shows
- [`docs/kravunderlag.md`](docs/kravunderlag.md) — summary and requirements
- Design tokens come from [hfa-ds](https://github.com/larswpettersson/hfa-ds); the colours in `FETA.html` are copies under the token names, and the tests in hfa-ds check them.

## Tests

The tests live in hfa-ds (`tests/feta/` and `tests/shared/`) and run against this repository checked out next to it: `npm test` in hfa-ds.

## License

[MIT](LICENSE)
