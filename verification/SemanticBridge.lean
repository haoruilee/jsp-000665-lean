module

public import JSP000665

/-!
# Standalone Semantic Bridge & Axiom Audit for JSP-000665 (Erdős Problem #808)

Verifies that `JSP000665.erdos_808` and `JSP000665.erdos_808_positive` unfold directly to
raw Mathlib `SimpleGraph.edgeFinset` / `Finset.image` / `Sym2.lift` expressions (exact type
correspondence with `FormalConjectures.ErdosProblems.808`), and prints their axioms.
-/

@[expose] public section

namespace JSP000665.SemanticBridge

/-- Exact statement of `Erdos808.erdos_808` in raw Mathlib primitives. -/
theorem erdos_808_bridge :
    ¬ ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε →
      ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] (a : V ↪ ℕ),
        ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
          n₀ ≤ Fintype.card V →
          (Fintype.card V : ℝ) ^ (1 + c) ≤ (G.edgeFinset.card : ℝ) →
          (Fintype.card V : ℝ) ^ (1 + c - ε) ≤
            max
              ((G.edgeFinset.image (Sym2.lift ⟨fun u v ↦ a u + a v, fun u v ↦ add_comm (a u) (a v)⟩)).card : ℝ)
              ((G.edgeFinset.image (Sym2.lift ⟨fun u v ↦ a u * a v, fun u v ↦ mul_comm (a u) (a v)⟩)).card : ℝ) :=
  JSP000665.erdos_808

/-- Exact statement of `Erdos808.erdos_808.variants.positive` in raw Mathlib primitives. -/
theorem erdos_808_positive_bridge :
    ¬ ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε →
      ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] (a : V ↪ ℕ), (∀ v, 0 < a v) →
        ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
          n₀ ≤ Fintype.card V →
          (Fintype.card V : ℝ) ^ (1 + c) ≤ (G.edgeFinset.card : ℝ) →
          (Fintype.card V : ℝ) ^ (1 + c - ε) ≤
            max
              ((G.edgeFinset.image (Sym2.lift ⟨fun u v ↦ a u + a v, fun u v ↦ add_comm (a u) (a v)⟩)).card : ℝ)
              ((G.edgeFinset.image (Sym2.lift ⟨fun u v ↦ a u * a v, fun u v ↦ mul_comm (a u) (a v)⟩)).card : ℝ) :=
  JSP000665.erdos_808_positive

/-- Quantitative ARS20 Theorem 3 bridge in raw Mathlib primitives. -/
theorem ars_theorem_3_bridge :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ m₀ : ℕ, ∃ (V : Type) (_ : Fintype V) (a : V ↪ ℕ), (∀ v, 0 < a v) ∧
        ∃ (G : SimpleGraph V) (_ : DecidableRel G.Adj),
          m₀ ≤ Fintype.card V ∧
          2 ≤ Fintype.card V ∧
          c₁ * (Fintype.card V : ℝ) ^ ((5 : ℝ) / 3) /
              (Real.log (Fintype.card V : ℝ)) ^ ((1 : ℝ) / 3) ≤
            (G.edgeFinset.card : ℝ) ∧
          ((G.edgeFinset.image (Sym2.lift ⟨fun u v ↦ a u + a v, fun u v ↦ add_comm (a u) (a v)⟩)).card : ℝ) +
              ((G.edgeFinset.image (Sym2.lift ⟨fun u v ↦ a u * a v, fun u v ↦ mul_comm (a u) (a v)⟩)).card : ℝ) ≤
            c₂ * ((Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ)) ^ ((4 : ℝ) / 3) :=
  JSP000665.ars_theorem_3

#print axioms JSP000665.erdos_808
#print axioms JSP000665.erdos_808_positive
#print axioms JSP000665.ars_theorem_3

end JSP000665.SemanticBridge
