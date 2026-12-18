# Pre-Submission Mechanical Verification Report (`lean-verify` / `audit.py`)

- **Problem**: `JSP-000665` (Erdős Problem #808 — Strong Erdős–Szemerédi Conjecture along graph edges; Alon–Ruzsa–Solymosi 2020, Theorem 3)
- **Repository**: `https://github.com/haoruilee/jsp-000665-lean`
- **Pinned Proof Commit A**: `6200447f93b2017a75d378812bfcd597778975f1` (`2026-12-18T06:53:12+00:00`)
- **Toolchain**: `leanprover/lean4:v4.36.0` (pure `mathlib4` `v4.36.0`, rev `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
- **Audit Tool**: `TheJustinSunPrize/awards` `skills/lean-verify/scripts/audit.py` (`preflight` + `run`)

## Mechanical Summary

- `audit.py preflight`: **exit 0** (`ready_for_target_checks`)
- `audit.py run`: **exit 0** (`6/6` targets `standard_axioms_only`)
- `lake build JSP000665 verification.SemanticBridge`: **exit 0** (`7224` jobs, `0` warnings, `0` errors)
- `lake env lean --trust=0 -DwarningAsError=true` on all 5 `.lean` files: **exit 0**
- Per-leaf-module `lake env leanchecker` (`JSP000665.Defs`, `JSP000665.Construction`, `JSP000665.Main`, `verification.SemanticBridge`): **4/4 exit 0**
- `lake exe runLinter --no-build` on all 5 modules: **5/5 passed**

## Target Audit Matrix

| Target ID | Module | Declaration | Role | `audit.py` Result | Observed Axioms |
| --- | --- | --- | --- | --- | --- |
| `t-erdos-808` | `JSP000665.Main` | `JSP000665.erdos_808` | `theorem` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `t-erdos-808-pos` | `JSP000665.Main` | `JSP000665.erdos_808_positive` | `theorem` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `t-ars-thm3` | `JSP000665.Main` | `JSP000665.ars_theorem_3` | `theorem` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `b-erdos-808` | `verification.SemanticBridge` | `JSP000665.SemanticBridge.erdos_808_bridge` | `bridge` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `b-erdos-808-pos` | `verification.SemanticBridge` | `JSP000665.SemanticBridge.erdos_808_positive_bridge` | `bridge` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `b-ars-thm3` | `verification.SemanticBridge` | `JSP000665.SemanticBridge.ars_theorem_3_bridge` | `bridge` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
