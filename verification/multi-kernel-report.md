# Independent Multi-Kernel Verification Report (`JSP-000665`)

This report records independent external kernel verification of the exact Proof Commit A
(`6200447f93b2017a75d378812bfcd597778975f1`) exported from `JSP000665.Main` using Lean `v4.36.0`'s
`leanexport` and checked by two completely independent Rust kernels:

1. **`con-ron --verified`** (formally verified external Lean 4 kernel checker)
2. **`nanoda_bin 0.4.17`** (independent Rust Lean 4 kernel checker with `unpermitted_axiom_hard_error: true` and `permitted_axioms: ["propext", "Classical.choice", "Quot.sound"]`)

## Summary

- **Proof Commit A**: `6200447f93b2017a75d378812bfcd597778975f1`
- **Exported module**: `JSP000665.Main`
- **Exported target declarations**: `JSP000665.erdos_808`, `JSP000665.erdos_808_positive`, `JSP000665.ars_theorem_3`
- **Export artifact**: `158.27 MiB` (`165,961,500` bytes), SHA-256 `86422643f4fcc63fe604f68f9f5f5417aa4313db568d3a719f1483582b2f9d53`, exported in `5.1s`
- **Kernel 1 (Lean `v4.36.0` + `leanchecker`)**: **PASS** (`--trust=0 -DwarningAsError=true` + per-module `leanchecker` exit `0`)
- **Kernel 2 (`con-ron --verified --jobs=8`)**: **PASS** (`exit 0`, `6.3s`, `con-ron: accepted 28279 declarations (--verified)`)
- **Kernel 3 (`nanoda_bin 0.4.17`)**: **PASS** (`exit 0`, `6.8s`, `Checked 29823 declarations with no typechecker errors`; `unpermitted_axiom_hard_error: true`, `permitted_axioms: ["propext", "Classical.choice", "Quot.sound"]`)

## Raw Kernel Outputs

### `con-ron --verified --jobs=8`
```text
STDOUT:
con-ron: accepted 28279 declarations (--verified)

STDERR:
con-ron: 1 inductive blocks modelled in-process: Lean.Syntax (30 generated records, checked by the fold as declarations and not counted as records of the file)
```

### `nanoda_bin 0.4.17`
```text
Config:
{
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "print_success_message": true
}

STDOUT:
Checked 29823 declarations with no typechecker errors, 1 pretty printer errors: [
    "Unable to print axioms",
]
```
