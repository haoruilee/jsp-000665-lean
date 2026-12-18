# JSP-000665 (Erdős Problem #808) — Lean 4 Formalization

Clean-room Lean 4 (`v4.36.0`, pure Mathlib) formalization disproving the Strong Erdős–Szemerédi Conjecture on sums and products along the edges of a dense graph (Erdős [Er77c]; Erdős–Szemerédi [ErSz83]), following Alon, Ruzsa, and Solymosi (2020), *Sums, products and ratios along the edges of a graph*, *Publ. Mat.* **64** (2020), 143–155 (`arXiv:1802.06405`, Theorem 3).

## Main Theorems

- [`JSP000665.ars_theorem_3`](JSP000665/Main.lean): For arbitrarily large $m_0$, there exist a finite set $V$ of positive integers with $m = |V| \ge m_0$ and a simple graph $G$ on $V$ with $|E(G)| \ge \frac{1}{10} m^{5/3} / (\log m)^{1/3}$ edges such that $|A +_G A| + |A \cdot_G A| \le 36 (m \log m)^{4/3}$.
- [`JSP000665.erdos_808_positive`](JSP000665/Main.lean): Disproof of the Strong Erdős–Szemerédi Conjecture for positive integers ($A \subset \mathbb{N}_{>0}$), matching `FormalConjectures.ErdosProblems.808` (`erdos_808.variants.positive`).
- [`JSP000665.erdos_808`](JSP000665/Main.lean): Disproof of the Strong Erdős–Szemerédi Conjecture for natural numbers ($A \subset \mathbb{N}$), matching `FormalConjectures.ErdosProblems.808` (`erdos_808`).

## Verification

```bash
lake exe cache get
lake build JSP000665 verification.SemanticBridge
lake env lean --trust=0 -DwarningAsError=true JSP000665/Defs.lean
lake env lean --trust=0 -DwarningAsError=true JSP000665/Construction.lean
lake env lean --trust=0 -DwarningAsError=true JSP000665/Main.lean
lake env lean --trust=0 -DwarningAsError=true JSP000665.lean
lake env lean --trust=0 -DwarningAsError=true verification/SemanticBridge.lean
lake env leanchecker JSP000665.Defs
lake env leanchecker JSP000665.Construction
lake env leanchecker JSP000665.Main
lake env leanchecker verification.SemanticBridge
```

*(Note: Lean `v4.36.0`'s `leanchecker` should be invoked per leaf module, one module per process.)*

All three headline theorems depend only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`, with zero `sorry`, `admit`, `axiom`, or `native_decide`.

## Attribution

- **Mathematical solvers**: Noga Alon, Imre Z. Ruzsa, and József Solymosi, *Sums, products and ratios along the edges of a graph*, *Publ. Mat.* **64** (2020), 143–155 (`arXiv:1802.06405`, Theorem 3).
- **Lean 4 formalization author**: `@haoruilee` (clean-room formalization using pure Mathlib `v4.36.0`).

## License

Apache License 2.0 (see [LICENSE](LICENSE)).
