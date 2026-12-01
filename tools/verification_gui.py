#!/usr/bin/env python3
"""Desktop launcher for the MESI/MOESI and handoff verification scripts."""
from __future__ import annotations

import queue
import shlex
import tempfile
import threading
import tkinter as tk
from tkinter import filedialog, messagebox, ttk
from datetime import datetime
from pathlib import Path

from gui_runner import (PRESETS, build_commands, composition_findings, composition_rule_details, parse_line_counts, read_summaries, render_run_report,
                        assess_run, read_log_tail, run_history, solver_environment, summarize_result, update_run_record,
                        starvation_details, starvation_findings)
from gui_jobs import ProcessBatch


class VerificationGUI:
    def __init__(self, root: tk.Tk):
        self.root = root
        self.root.title("Compositional Proof Studio")
        self.root.geometry("1120x1000")
        self.root.minsize(900, 780)
        self._configure_theme()
        self.events: queue.Queue = queue.Queue(maxsize=1000)
        self.worker: threading.Thread | None = None
        self.running = False
        self.closing = False
        self.last_output = Path(tempfile.gettempdir()) / "cache-proof-verification-gui"

        self.kind = tk.StringVar(value="compose")
        self.cores = tk.IntVar(value=4)
        self.variant = tk.StringVar(value="both")
        self.timeout = tk.IntVar(value=20000)
        self.lines_text = tk.StringVar(value="2")
        self.mutants = tk.BooleanVar(value=False)
        self.candidate = tk.StringVar(value="Pairwise acknowledgements")
        self.search_query = tk.StringVar()
        self.history_value = tk.StringVar()

        self._build()
        self.root.protocol("WM_DELETE_WINDOW", self._on_close)
        self.root.after(100, self._poll_events)

    def _configure_theme(self):
        self.colors = {
            "page": "#eef2f7", "surface": "#ffffff", "ink": "#172033",
            "muted": "#5e6b82", "navy": "#172b4d", "blue": "#2563eb",
            "blue_active": "#1d4ed8", "line": "#d7dfeb", "amber": "#fff4d6",
            "amber_ink": "#805b00", "console": "#111827", "console_ink": "#e5edf8",
        }
        self.root.configure(background=self.colors["page"])
        self.style = ttk.Style(self.root)
        try:
            self.style.theme_use("clam")
        except tk.TclError:
            pass
        self.style.configure("TFrame", background=self.colors["page"])
        self.style.configure("Card.TFrame", background=self.colors["surface"])
        self.style.configure("TLabel", background=self.colors["page"], foreground=self.colors["ink"], font=("TkDefaultFont", 10))
        self.style.configure("Card.TLabel", background=self.colors["surface"], foreground=self.colors["ink"])
        self.style.configure("Setting.TLabel", background=self.colors["surface"], foreground=self.colors["ink"])
        self.style.configure("Muted.TLabel", background=self.colors["page"], foreground=self.colors["muted"])
        self.style.configure("Header.TLabel", background=self.colors["navy"], foreground="#ffffff", font=("TkDefaultFont", 19, "bold"))
        self.style.configure("HeaderSub.TLabel", background=self.colors["navy"], foreground="#d7e2f2", font=("TkDefaultFont", 10))
        self.style.configure("TLabelframe", background=self.colors["surface"], bordercolor=self.colors["line"], relief="solid", borderwidth=1)
        self.style.configure("TLabelframe.Label", background=self.colors["surface"], foreground=self.colors["navy"], font=("TkDefaultFont", 10, "bold"))
        self.style.configure("TButton", padding=(12, 7), font=("TkDefaultFont", 10))
        self.style.configure("Run.TButton", background=self.colors["blue"], foreground="#ffffff", padding=(15, 8), font=("TkDefaultFont", 10, "bold"))
        self.style.map("Run.TButton", background=[("active", self.colors["blue_active"]), ("disabled", "#aab8cc")], foreground=[("disabled", "#f5f7fa")])
        self.style.configure("Stop.TButton", foreground="#9f2d38")
        self.style.configure("TCheckbutton", background=self.colors["surface"], foreground=self.colors["ink"], padding=3)
        self.style.configure("TCombobox", padding=5)
        self.style.configure("TSpinbox", padding=4)
        self.style.configure("TProgressbar", background=self.colors["blue"], troughcolor="#dce5f2",
                             bordercolor=self.colors["page"], lightcolor=self.colors["blue"],
                             darkcolor=self.colors["blue"], thickness=6)

    def _build(self):
        outer = ttk.Frame(self.root, padding=14)
        outer.pack(fill="both", expand=True)
        header = tk.Frame(outer, background=self.colors["navy"], padx=18, pady=12)
        header.pack(fill="x", pady=(0, 14))
        ttk.Label(header, text="Compositional Proof Studio", style="Header.TLabel").pack(anchor="w")
        ttk.Label(header, text=f"Check a component change and reuse compatible client proofs.  ·  {solver_environment()}", style="HeaderSub.TLabel").pack(anchor="w", pady=(4, 0))
        notice = tk.Frame(outer, background=self.colors["amber"], padx=12, pady=8,
                          highlightbackground="#ecd28c", highlightthickness=1)
        notice.pack(fill="x", pady=(0, 10))
        tk.Label(notice, text="Proof scope", background=self.colors["amber"], foreground=self.colors["amber_ink"], font=("TkDefaultFont", 9, "bold")).pack(side="left", padx=(0, 8))
        tk.Label(notice, text="Fixed abstract models; no full SC refinement, global temporal liveness, RTL, or arbitrary-core theorem.",
                 background=self.colors["amber"], foreground=self.colors["amber_ink"], anchor="w", justify="left", wraplength=890).pack(side="left", fill="x", expand=True)
        settings = ttk.LabelFrame(outer, text="Choose a verification", padding=12)
        settings.pack(fill="x", pady=(0, 10))
        for col, weight in ((1, 2), (3, 1), (5, 1)):
            settings.columnconfigure(col, weight=weight)
        ttk.Label(settings, text="Check", style="Setting.TLabel").grid(row=0, column=0, sticky="w")
        check = ttk.Combobox(settings, textvariable=self.kind, state="readonly", width=34,
            values=("compose", "starvation", "line-rule", "safety", "progress", "focused", "handoff", "witnesses", "mutants", "unit-tests"))
        check.grid(row=0, column=1, padx=(8, 20), sticky="w")
        check.bind("<<ComboboxSelected>>", self._refresh_description)

        ttk.Label(settings, text="Cores", style="Setting.TLabel").grid(row=0, column=2, sticky="w")
        ttk.Spinbox(settings, from_=1, to=32, textvariable=self.cores, width=7).grid(row=0, column=3, padx=(8, 20), sticky="w")
        ttk.Label(settings, text="Protocols", style="Setting.TLabel").grid(row=0, column=4, sticky="w")
        self.protocol_choice = ttk.Combobox(settings, textvariable=self.variant, state="readonly", width=10,
                                            values=("MESI", "MOESI", "both"))
        self.protocol_choice.grid(row=0, column=5, padx=(8, 0), sticky="w")

        ttk.Label(settings, text="Line counts", style="Setting.TLabel").grid(row=1, column=0, sticky="w", pady=(12, 0))
        line_frame = ttk.Frame(settings)
        line_frame.grid(row=1, column=1, columnspan=3, sticky="w", pady=(12, 0))
        self.lines_entry = ttk.Entry(line_frame, textvariable=self.lines_text, width=18)
        self.lines_entry.pack(side="left")
        ttk.Label(line_frame, text="e.g. 4 or 2, 4, 8", style="Setting.TLabel").pack(side="left", padx=8)
        ttk.Label(settings, text="Timeout per query (ms)", style="Setting.TLabel").grid(row=1, column=4, columnspan=2, sticky="w", pady=(12, 0))
        ttk.Spinbox(settings, from_=0, to=600000, increment=1000, textvariable=self.timeout, width=12).grid(row=2, column=4, sticky="w", pady=(5, 0))

        self.mutant_check = ttk.Checkbutton(settings, text="Run handoff negative controls (mutants)", variable=self.mutants)
        self.mutant_check.grid(row=2, column=0, columnspan=3, sticky="w", pady=(5, 0))
        self.description = ttk.Label(settings, text="", wraplength=850, style="Setting.TLabel")
        self.description.grid(row=3, column=0, columnspan=6, sticky="w", pady=(10, 0))

        self.compose_frame = ttk.LabelFrame(outer, text="Component change", padding=9)
        self.compose_frame.pack(fill="x", pady=(0, 10))
        change = ttk.Frame(self.compose_frame, style="Card.TFrame")
        change.pack(fill="x", pady=(0, 7))
        ttk.Label(change, text="Acknowledgement handler", style="Setting.TLabel").pack(side="left", padx=(0, 12))
        ttk.Combobox(change, textvariable=self.candidate, state="readonly", width=32,
                     values=("Baseline (one at a time)", "Pairwise acknowledgements")).pack(side="left")
        ttk.Label(change, text="Reference: baseline handler", style="Card.TLabel").pack(side="left", padx=12)
        chain = ttk.Frame(self.compose_frame, style="Card.TFrame")
        chain.pack(fill="x", pady=(0, 5))
        self.chain_labels = []
        for label in ("Fresh backend safety", "Handoff contracts", "Interface bridges", "Read + Store + CAS"):
            item = ttk.Label(chain, text=label, style="Card.TLabel", anchor="center", padding=(7, 3), relief="solid")
            item.pack(side="left", fill="x", expand=True)
            self.chain_labels.append(item)
            if label != "Read + Store + CAS":
                ttk.Label(chain, text="→", style="Card.TLabel", padding=5).pack(side="left")
        self.component_description = ttk.Label(self.compose_frame, text="Checks a local safety composition rule, its cache premises, and all Read/Store/CAS bridges.\nPairwise handling also checks local enabledness and wait-count descent. Use the starvation check for the conditional temporal theorem.",
                  style="Muted.TLabel", wraplength=980)
        self.component_description.pack(anchor="w", pady=(3, 0))

        presets = ttk.Frame(outer)
        presets.pack(fill="x", pady=(0, 10))
        ttk.Label(presets, text="Presets", style="Muted.TLabel").pack(side="left", padx=(0, 8))
        self.preset_name = tk.StringVar(value="Compose client proofs")
        ttk.Combobox(presets, textvariable=self.preset_name, values=tuple(PRESETS),
                     state="readonly", width=30).pack(side="left", padx=(0, 6))
        ttk.Button(presets, text="Apply preset", command=lambda: self._apply_preset(self.preset_name.get())).pack(side="left")
        self.presets_frame = presets

        output_row = ttk.Frame(outer, style="Card.TFrame", padding=(10, 8))
        output_row.pack(fill="x", pady=10)
        self.output_text = tk.StringVar(value=str(self.last_output))
        ttk.Label(output_row, text="Save results in").pack(side="left")
        ttk.Entry(output_row, textvariable=self.output_text).pack(side="left", fill="x", expand=True, padx=8)
        ttk.Button(output_row, text="Browse…", command=self._choose_output).pack(side="left")
        ttk.Label(output_row, text="Recent", style="Card.TLabel").pack(side="left", padx=(12, 4))
        self.history_combo = ttk.Combobox(output_row, textvariable=self.history_value, state="readonly", width=20)
        self.history_combo.pack(side="left")
        self.history_combo.bind("<Button-1>", lambda _event: self._refresh_history())
        ttk.Button(output_row, text="Load", command=self._load_history).pack(side="left", padx=(5, 0))

        actions = ttk.Frame(outer)
        actions.pack(fill="x", pady=(0, 8))
        self.run_button = ttk.Button(actions, text="▶  Compose & verify proofs", command=self._start, style="Run.TButton")
        self.run_button.pack(side="left")
        self.tests_button = ttk.Button(actions, text="Run all tests", command=self._run_unit_tests)
        self.tests_button.pack(side="left", padx=(8, 0))
        self.cancel_button = ttk.Button(actions, text="Stop run", command=self._cancel, state="disabled", style="Stop.TButton")
        self.cancel_button.pack(side="left", padx=8)
        ttk.Button(actions, text="Open results folder", command=self._open_results).pack(side="left")
        ttk.Button(actions, text="Preview / copy command", command=self._preview_commands).pack(side="left", padx=(8, 0))
        ttk.Button(actions, text="Export report", command=self._export_report).pack(side="left", padx=(8, 0))
        self.status = tk.StringVar(value="Ready")
        ttk.Label(actions, textvariable=self.status, style="Muted.TLabel").pack(side="right")
        self.progress = ttk.Progressbar(outer, mode="indeterminate", length=180)
        self.progress.pack(fill="x", pady=(0, 8))

        self.result_tabs = ttk.Notebook(outer)
        self.result_tabs.pack(fill="both", expand=True)
        result_box = ttk.Frame(self.result_tabs, padding=10, style="Card.TFrame")
        self.result_tabs.add(result_box, text="Proof results")
        self.summary = tk.Text(result_box, height=2, wrap="word", state="disabled", relief="flat",
                               background=self.colors["surface"], foreground=self.colors["ink"],
                               padx=8, pady=7, font=("TkDefaultFont", 10))
        self.summary.pack(fill="both", expand=True)
        self.summary.configure(yscrollcommand=(scroll_summary := ttk.Scrollbar(result_box, orient="vertical", command=self.summary.yview)).set)
        scroll_summary.pack(side="right", fill="y", before=self.summary)

        log_box = ttk.Frame(self.result_tabs, padding=8, style="Card.TFrame")
        self.result_tabs.add(log_box, text="Live output (last 10,000 lines; gui.log)")
        rule_box = ttk.Frame(self.result_tabs, padding=8, style="Card.TFrame")
        self.result_tabs.add(rule_box, text="Composition rule & evidence")
        self.rule_text = tk.Text(rule_box, wrap="word", state="disabled", relief="flat", padx=10, pady=10,
                                 font=("TkFixedFont", 10))
        rule_scroll = ttk.Scrollbar(rule_box, command=self.rule_text.yview)
        rule_scroll.pack(side="right", fill="y")
        self.rule_text.configure(yscrollcommand=rule_scroll.set)
        self.rule_text.pack(fill="both", expand=True)
        self._append(self.rule_text, composition_rule_details())
        search_row = ttk.Frame(log_box, style="Card.TFrame")
        search_row.grid(row=0, column=0, columnspan=2, sticky="ew", pady=(0, 6))
        ttk.Label(search_row, text="Find in log", style="Card.TLabel").pack(side="left")
        search_entry = ttk.Entry(search_row, textvariable=self.search_query, width=28)
        search_entry.pack(side="left", padx=7)
        search_entry.bind("<Return>", lambda _event: self._search_log())
        ttk.Button(search_row, text="Find next", command=self._search_log).pack(side="left")
        ttk.Button(search_row, text="Clear", command=self._clear_search).pack(side="left", padx=5)
        self.log = tk.Text(log_box, wrap="none", state="disabled", font=("TkFixedFont", 9),
                           background=self.colors["console"], foreground=self.colors["console_ink"],
                           insertbackground="#ffffff", selectbackground=self.colors["blue"],
                           relief="flat", padx=10, pady=9)
        scroll_y = ttk.Scrollbar(log_box, orient="vertical", command=self.log.yview)
        scroll_x = ttk.Scrollbar(log_box, orient="horizontal", command=self.log.xview)
        self.log.configure(yscrollcommand=scroll_y.set, xscrollcommand=scroll_x.set)
        self.log.grid(row=1, column=0, sticky="nsew")
        scroll_y.grid(row=1, column=1, sticky="ns")
        scroll_x.grid(row=2, column=0, sticky="ew")
        self.log.tag_configure("search_hit", background="#ffdc73", foreground="#172033")
        log_box.rowconfigure(1, weight=1)
        log_box.columnconfigure(0, weight=1)

        self._refresh_description()
        self._refresh_history()
        self._append(self.summary, "Choose a protocol and acknowledgement handler, then compose and verify.\n\n"
                     "Every composition includes Read, Store and CAS, two private speculative stores and one speculative read per core.\n"
                     "Fresh checks: backend safety, nine handoff contracts, all client bridges.\n"
                     "Reusable results: local client lemmas checked earlier in the same run.\n\n"
                     "New: inspect the local composition rule, handoff-to-client premise, and pair-ack progress in the Rule & evidence tab.\n"
                     "Select starvation to check the general conditional temporal theorem and concrete backend premises. Full SC refinement remains unproved.")

    def _refresh_description(self, _event=None):
        kind = self.kind.get()
        descriptions = {
            "compose": "Compare an acknowledgement handler with the baseline and check whether all client proofs still apply.",
            "starvation": "Check the general Lean temporal theorem and fresh concrete starvation premises for this handler. Requires Lean (LEAN_BIN or PATH). Fairness conditions apply.",
            "line-rule": "Prove abstract client safety for any finite positive number of lines, at this fixed core count. No concrete backend is instantiated.",
            "safety": "Fresh inductive safety, speculative-interface, coherence, and rank checks for the selected MESI/MOESI models.",
            "progress": "Progress premises for the original v2.0 backend; these do not verify a changed acknowledgement handler.",
            "focused": "Selected progress premises for the original v2.0 backend; no candidate progress or full temporal theorem.",
            "handoff": "Audit producer/consumer handoff assumptions, validate local client-proof reuse, and optionally run mutants.",
            "witnesses": "Find concrete MESI/MOESI traces for E-to-M, E-to-S, dirty O sharing, and O-to-M behavior.",
            "mutants": "Run deliberately incorrect MESI/MOESI transition controls; these should produce SAT safety violations.",
            "unit-tests": "Run the repository’s full Python unittest suite and show the test output.",
        }
        self.description.configure(text=descriptions[kind])
        self.mutant_check.configure(state="normal" if kind in ("handoff", "compose") else "disabled")
        self.run_button.configure(text="▶  Compose & verify proofs" if kind == "compose" else "▶  Run selected check")
        if kind in ("compose", "starvation") and not self.compose_frame.winfo_manager():
            self.compose_frame.pack(fill="x", pady=(0, 10), before=self.presets_frame)
        elif kind not in ("compose", "starvation"):
            self.compose_frame.pack_forget()
        self.component_description.configure(text=("Every issued Read/Store/CAS eventually completes under weak line/ask fairness and strong completion fairness.\nChecks fresh invariant induction, ranks, real enabled successors, witnesses and negative controls. Concrete SMT validity is trusted."
            if kind == "starvation" else "Checks local safety composition, handoff contracts and Read/Store/CAS bridges. Pairwise handling adds local progress checks.\nThis composition run does not check temporal liveness; choose starvation to check the conditional theorem."))
        names = (("Fresh induction", "Request rank", "Frontend premises", "Lean temporal theorem") if kind == "starvation"
                 else ("Fresh backend safety", "Handoff contracts", "Interface bridges", "Read + Store + CAS"))
        for label, name in zip(self.chain_labels, names):
            label.configure(text=name)
        lines_enabled = kind not in ("mutants", "unit-tests", "line-rule")
        self.lines_entry.configure(state="normal" if lines_enabled else "disabled")
        self.protocol_choice.configure(state="readonly" if kind in ("compose", "starvation", "handoff", "safety", "progress") else "disabled")

    def _choose_output(self):
        selected = filedialog.askdirectory(initialdir=self.output_text.get() or str(self.last_output), mustexist=False)
        if selected:
            self.output_text.set(selected)
            self._refresh_history()

    def _apply_preset(self, name: str):
        preset = PRESETS[name]
        self.kind.set(preset["kind"])
        self.cores.set(preset["cores"])
        self.variant.set(preset["variant"])
        self.timeout.set(preset["timeout_ms"])
        self.lines_text.set(", ".join(map(str, preset["lines"])))
        self._refresh_description()

    def _selected_commands(self):
        lines = [] if self.kind.get() in ("unit-tests", "line-rule") else parse_line_counts(self.lines_text.get())
        output = Path(self.output_text.get()).expanduser().resolve()
        return build_commands(self.kind.get(), self.cores.get(), lines, self.variant.get(),
                              self.timeout.get(), output, self.mutants.get(),
                              self._candidate_key())

    def _candidate_key(self):
        return "baseline" if self.candidate.get() == "Baseline (one at a time)" else "batch_ack"

    def _preview_commands(self):
        try:
            commands = self._selected_commands()
            preview = "\n\n".join(shlex.join(command) for command in commands)
        except (ValueError, TypeError, tk.TclError) as exc:
            messagebox.showerror("Invalid settings", str(exc))
            return
        window = tk.Toplevel(self.root)
        window.title("Command preview")
        window.geometry("820x360")
        frame = ttk.Frame(window, padding=12)
        frame.pack(fill="both", expand=True)
        ttk.Label(frame, text="Commands about to run", font=("TkDefaultFont", 12, "bold")).pack(anchor="w", pady=(0, 8))
        text = tk.Text(frame, wrap="word", font=("TkFixedFont", 9), padx=8, pady=8)
        text.pack(fill="both", expand=True)
        text.insert("1.0", preview)
        text.configure(state="disabled")
        actions = ttk.Frame(frame)
        actions.pack(fill="x", pady=(8, 0))
        ttk.Button(actions, text="Copy commands", command=lambda: self._copy_commands(preview)).pack(side="left")
        ttk.Button(actions, text="Close", command=window.destroy).pack(side="right")

    def _copy_commands(self, commands: str):
        self.root.clipboard_clear()
        self.root.clipboard_append(commands)
        self.status.set("Commands copied")

    def _search_log(self):
        query = self.search_query.get().strip()
        self.log.tag_remove("search_hit", "1.0", "end")
        if not query:
            return
        start = self.log.index("insert")
        match = self.log.search(query, start, stopindex="end", nocase=True)
        if not match:
            match = self.log.search(query, "1.0", stopindex="end", nocase=True)
        if match:
            end = f"{match}+{len(query)}c"
            self.log.tag_add("search_hit", match, end)
            self.log.mark_set("insert", end)
            self.log.see(match)

    def _clear_search(self):
        self.search_query.set("")
        self.log.tag_remove("search_hit", "1.0", "end")

    def _refresh_history(self):
        runs = run_history(Path(self.output_text.get()).expanduser())
        self.history_paths = {run.name: run for run in runs}
        self.history_combo.configure(values=tuple(self.history_paths))
        if self.history_value.get() not in self.history_paths:
            self.history_value.set(next(iter(self.history_paths), ""))

    def _load_history(self):
        if self.running:
            messagebox.showinfo("Run in progress", "Wait for the current run to finish before loading another run.")
            return
        run_dir = self.history_paths.get(self.history_value.get())
        if not run_dir:
            messagebox.showinfo("No previous run", "There are no saved runs in this output folder yet.")
            return
        self.current_run = run_dir
        summaries = read_summaries(run_dir)
        lines = [f"Run: {run_dir.name}"]
        for item in summaries:
            status, count, _ = summarize_result(item)
            lines.append(f"{status}: {item['path'].relative_to(run_dir)}" + (f" ({count} result entries)" if count is not None else ""))
            if "client_lemmas_reused" in item["data"] or "symbolic_lines" in item["data"]:
                lines.extend(composition_findings(item["data"]))
            if "temporal_theorem" in item["data"]:
                lines.extend(starvation_findings(item["data"]))
        if not summaries:
            lines.append("No complete verifier summary was saved.")
        self._show_rule_evidence(summaries)
        self._clear(self.summary)
        self._append(self.summary, "\n".join(lines))
        log_path = run_dir / "gui.log"
        self._clear(self.log)
        if log_path.is_file():
            try:
                self._append(self.log, read_log_tail(log_path))
            except OSError as exc:
                self._append(self.log, f"Could not read saved log: {exc}\n")
        self.status.set(f"Loaded {run_dir.name}")
        self.result_tabs.select(0)

    def _export_report(self):
        run_dir = getattr(self, "current_run", None)
        if not run_dir or not (run_dir / "run.json").is_file():
            messagebox.showinfo("No run to export", "Run or load a verification first.")
            return
        try:
            target = run_dir / "run-report.md"
            target.write_text(render_run_report(run_dir), encoding="utf-8")
            self.status.set(f"Report saved: {target.name}")
        except (OSError, ValueError) as exc:
            messagebox.showerror("Could not export report", str(exc))

    def _show_rule_evidence(self, summaries):
        self._clear(self.rule_text)
        temporal = next((s["data"] for s in summaries if "temporal_theorem" in s["data"]), None)
        evidence = next((s["data"] for s in summaries if "composition_rule" in s["data"] or "symbolic_lines" in s["data"]), None)
        self._append(self.rule_text, starvation_details(temporal) if temporal is not None else composition_rule_details(evidence if evidence is not None else {}))
        self.rule_text.see("1.0")

    def _append(self, widget: tk.Text, text: str):
        widget.configure(state="normal")
        widget.insert("end", text)
        if widget is getattr(self, "log", None):
            lines = int(widget.index("end-1c").split(".")[0])
            if lines > 10000:
                widget.delete("1.0", f"{lines - 10000 + 1}.0")
        widget.see("end")
        widget.configure(state="disabled")

    def _start(self):
        if self.running or self.closing:
            return
        try:
            lines = [] if self.kind.get() in ("unit-tests", "line-rule") else parse_line_counts(self.lines_text.get())
            output = Path(self.output_text.get()).expanduser().resolve()
            commands = self._selected_commands()
        except (ValueError, TypeError, tk.TclError) as exc:
            messagebox.showerror("Invalid settings", str(exc))
            return
        run_dir = output / datetime.now().strftime("run_%Y%m%d_%H%M%S_%f")
        try:
            run_dir.mkdir(parents=True)
        except OSError as exc:
            messagebox.showerror("Cannot save results", str(exc))
            return
        # Rewrite each output path under this unique run directory.
        for command in commands:
            for flag in ("--out", "--output-dir"):
                if flag in command:
                    i = command.index(flag)
                    old = Path(command[i + 1])
                    command[i + 1] = str(run_dir / old.relative_to(output))
            if self.kind.get() == "mutants":
                command[-1] = str(run_dir / "mutants")
        self.current_run = run_dir
        self.run_commands = commands
        self.run_kind = self.kind.get()
        self.jobs = ProcessBatch(Path(__file__).resolve().parents[1])
        self.running = True
        self.command_index = 0
        self._clear(self.log)
        self._clear(self.summary)
        self._clear(self.rule_text)
        self._append(self.rule_text, "Checking the Lean starvation theorem and concrete premises.\nNo temporal result is established until this run finishes."
                     if self.run_kind == "starvation" else composition_rule_details())
        self.result_tabs.select(1)
        self.run_button.configure(state="disabled")
        self.tests_button.configure(state="disabled")
        self.cancel_button.configure(state="normal")
        self.status.set("Running")
        self._append(self.log, f"Results: {run_dir}\n\n")
        self._write_run_manifest({
            "state": "running",
            "kind": self.kind.get(),
            "cores": self.cores.get(),
            "lines": "any finite N >= 1 (abstract interface)" if self.kind.get() == "line-rule" else lines,
            "variant": "backend-independent abstract interface" if self.kind.get() == "line-rule" else self.variant.get(),
            "candidate": None if self.kind.get() == "line-rule" else self._candidate_key(),
            "timeout_ms": self.timeout.get(),
            "solver_environment": solver_environment(),
            "commands": commands,
            "started_at": datetime.now().astimezone().isoformat(),
        })
        self._refresh_history()
        self.worker = threading.Thread(target=self._run_worker, daemon=True)
        self.worker.start()

    def _run_unit_tests(self):
        self.kind.set("unit-tests")
        self._refresh_description()
        self._start()

    def _write_run_manifest(self, manifest: dict):
        try:
            update_run_record(self.current_run, manifest)
        except OSError as exc:
            self._append(self.log, f"Could not save run metadata: {exc}\n")

    def _clear(self, widget: tk.Text):
        widget.configure(state="normal")
        widget.delete("1.0", "end")
        widget.configure(state="disabled")

    def _run_worker(self):
        self.jobs.run(self.run_commands, self.current_run,
                      lambda event, value: self.events.put((event, value)))

    def _cancel(self):
        if self.running:
            self.jobs.cancel()
            self.status.set("Stopping…")

    def _on_close(self):
        if self.running:
            self.closing = True
            self._cancel()
        else:
            self.root.destroy()

    def _poll_events(self):
        try:
            for _ in range(200):
                event, value = self.events.get_nowait()
                if event == "text":
                    self._append(self.log, value)
                elif event == "finished":
                    self._finished(value)
                elif event == "job":
                    index, total = value
                    self.status.set(f"Running configuration {index} of {total}")
                    self.progress.start(12)
                elif event == "job_done":
                    index, total = value
                    self.progress.stop()
                    self.status.set(f"Completed {index} of {total} configurations")
        except queue.Empty:
            pass
        self.root.after(100, self._poll_events)

    def _finished(self, outcome):
        self.running = False
        self.progress.stop()
        self.run_button.configure(state="normal")
        self.tests_button.configure(state="normal")
        self.cancel_button.configure(state="disabled")
        summaries = read_summaries(self.current_run)
        state = assess_run(self.run_kind, len(self.run_commands), outcome, summaries)
        lines = []
        for item in summaries:
            status, count, _ = summarize_result(item)
            suffix = f" ({count} result entries)" if count is not None else ""
            data = item["data"]
            if isinstance(data.get("solver_version"), str):
                suffix += f" · Z3 {data['solver_version']}"
            reused = data.get("client_lemmas_reused")
            if isinstance(reused, int):
                suffix += f" · {reused} client lemmas reused"
            lines.append(f"{status}: {item['path'].relative_to(self.current_run)}{suffix}")
            if "client_lemmas_reused" in data or "symbolic_lines" in data:
                lines.extend(composition_findings(data))
            if "temporal_theorem" in data:
                lines.extend(starvation_findings(data))
        if not lines:
            lines.append("No complete summary file was produced. Check the live output for errors or an interrupted run.")
        self._show_rule_evidence(summaries)
        self._append(self.summary, "\n".join(lines))
        self.result_tabs.select(0)
        self.status.set({"completed": "Completed", "failed": "Failed", "cancelled": "Cancelled", "incomplete": "Incomplete — check output"}[state])
        self.output_text.set(str(self.current_run.parent))
        self._write_run_manifest({
            "state": state, "process_outcome": outcome,
            "completed_at": datetime.now().astimezone().isoformat(),
            "commands": self.run_commands,
            "summaries": [{"file": str(item["path"].relative_to(self.current_run)),
                           "status": summarize_result(item)[0]} for item in summaries],
        })
        if self.closing:
            self.root.after_idle(self.root.destroy)

    def _open_results(self):
        path = self.current_run if hasattr(self, "current_run") and self.current_run.exists() else Path(self.output_text.get())
        try:
            import os
            import subprocess as sp
            if os.name == "nt":
                sp.Popen(["explorer", str(path)])
            elif sys_platform() == "darwin":
                sp.Popen(["open", str(path)])
            else:
                sp.Popen(["xdg-open", str(path)])
        except OSError as exc:
            messagebox.showerror("Cannot open folder", str(exc))


def sys_platform():
    import sys
    return sys.platform


def main():
    try:
        root = tk.Tk()
    except tk.TclError as exc:
        raise SystemExit(f"Could not open the desktop window. Run this command in a graphical desktop session: {exc}")
    VerificationGUI(root)
    root.mainloop()


if __name__ == "__main__":
    main()
