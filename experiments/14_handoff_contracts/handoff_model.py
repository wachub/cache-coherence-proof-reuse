"""Small, isolated edits of the asynchronous v2.0 MESI/MOESI model.

The safe edit adds pairwise acknowledgement consumption, an atomic macro of
two existing directory steps. No historical experiment is modified. The four
other edits are deliberately broken negative controls, never release models.
"""
from __future__ import annotations

from itertools import combinations
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "experiments/12_mesi_moesi"))
from extended_system import ExtendedFairSpec
from extended_protocol import ExtendedProtocol
from cache_smt_verifier import a, eq

EDITS = ("baseline", "batch_ack", "early_ack", "early_grant", "early_release", "drop_dirty")
SAFE_EDITS = ("baseline", "batch_ack")


class HandoffProtocol(ExtendedProtocol):
    def __init__(self, cores, variant, edit):
        if edit not in EDITS:
            raise ValueError(f"Unknown protocol edit: {edit}")
        self.edit = edit
        super().__init__(cores, variant)

    def step(self, guard, patch, label):
        patch = dict(patch)
        if self.edit == "early_ack" and label.startswith("net:deliver_inv_c"):
            c = int(label.rsplit("c", 1)[1])
            if patch.pop(f"mode_{c}") != "0":
                raise ValueError("Invalidation template changed")
        elif self.edit == "early_grant" and label.startswith("dir:grant_M_c"):
            for c in range(self.n):
                old = f"(not {self.L('wait', c)})"
                if guard.count(old) != 1:
                    raise ValueError("Grant guard template changed")
                guard = guard.replace(old, "true")
        elif self.edit == "early_release" and label.startswith("dir:accept_gack_c"):
            c = int(label.rsplit("c", 1)[1])
            old = self.L("gack", c)
            # The exact guard is checked before removing a single conjunct.
            expected = a(old, eq(self.v("tx"), str(c)), eq(self.v("phase"), "1"))
            if guard != expected:
                raise ValueError("Grant acknowledgement template changed")
            guard = a(eq(self.v("tx"), str(c)), eq(self.v("phase"), "1"))
        elif self.edit == "drop_dirty" and label.startswith("dir:accept_wb_drop_c"):
            if "mem" not in patch:
                raise ValueError("Dirty response template changed")
            del patch["mem"]
        return super().step(guard, patch, label)

    def transitions(self):
        steps = super().transitions()
        if self.edit == "batch_ack":
            for c, d in combinations(range(self.n), 2):
                patch = {f"{field}_{i}": "false"
                         for i in (c, d) for field in ("ack", "wait", "share")}
                guard = a(*(self.L(field, i) for i in (c, d) for field in ("ack", "wait")))
                steps.append(self.step(guard, patch, f"dir:accept_ack_pair_c{c}_c{d}"))
        return steps


class HandoffSpec(ExtendedFairSpec):
    def __init__(self, cores=4, lines=2, variant="MESI", edit="baseline"):
        super().__init__(cores, lines, variant)
        self.edit = edit
        replacement = HandoffProtocol(cores, variant, edit)
        if replacement.types != self.p.types:
            raise ValueError("The handoff adapter requires an unchanged state layout")
        self.p = replacement
