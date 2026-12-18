module

public import JSP000665.Construction
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# JSP-000665 / Erdős Problem #808: Main Theorems

Unconditional clean-room Lean 4 formalization of:
1. **Alon–Ruzsa–Solymosi (2020), Theorem 3** (`ars_theorem_3`): for arbitrarily large `m ≥ m₀`,
   there exist a positive-integer set `A` of size `m` and a simple graph `G` on `A` with
   `Ω(m^{5/3} / (log m)^{1/3})` edges such that `|A +_G A| + |A ·_G A| = O((m log m)^{4/3})`.
2. **Disproof of the Strong Erdős–Szemerédi Conjecture for positive integers**
   (`erdos_808_positive`), matching `Erdos808.erdos_808.variants.positive`.
3. **Disproof of the Strong Erdős–Szemerédi Conjecture** (`erdos_808`), matching
   `Erdos808.erdos_808`.

## Reference
- P. Erdős, *Problems and results on combinatorial number theory. III*, Number Theory Day
  (Proc. Conf., Rockefeller Univ., New York, 1976), Lecture Notes in Math. **626** (1977),
  43–72 (`[Er77c]`).
- P. Erdős and E. Szemerédi, *On sums and products of integers*, Studies in Pure Mathematics
  (1983), 213–218 (`[ErSz83]`).
- N. Alon, I. Z. Ruzsa, and J. Solymosi, *Sums, products and ratios along the edges of a graph*,
  Publ. Mat. **64** (2020), 143–155 (`arXiv:1802.06405`, Theorem 3, `[ARS20]`).
-/

@[expose] public section

namespace JSP000665

/-- For all `x > 0` and `α > 0`, `log x ≤ x ^ α / α`. -/
private lemma log_le_rpow_div_self {x α : ℝ} (hx : 0 < x) (hα : 0 < α) :
    Real.log x ≤ x ^ α / α := by
  have h1 : Real.log (x ^ α) ≤ x ^ α - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx α)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hα]
  linarith

/-- For `N ≥ 5000`, `32 * log N ≤ N`. -/
private lemma thirtytwo_log_le_self (N : ℕ) (hN : 5000 ≤ N) :
    32 * Real.log (N : ℝ) ≤ (N : ℝ) := by
  have hN_ge : (5000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hsqrt : Real.log (N : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) / ((1 : ℝ) / 2) :=
    log_le_rpow_div_self hN_pos (by norm_num)
  have hsqrt2 : ((N : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = (N : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
    norm_num
  have h64 : (64 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) := by
    have hnonneg : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_nonneg hN_pos.le _
    nlinarith [hsqrt2]
  linarith

/-- Quantitative vertex, edge, sumset, and productset bounds for the ARS construction
at scale `N ≥ 5000`. -/
lemma ars_scale_bounds (N : ℕ) (hN : 5000 ≤ N) :
    let m : ℝ := (Fintype.card (ARSVertex N) : ℝ)
    (N : ℝ) ^ 5 ≤ m ∧
    m ≤ (N : ℝ) ^ 6 ∧
    2 ≤ Fintype.card (ARSVertex N) ∧
    (1 / 10 : ℝ) * m ^ ((5 : ℝ) / 3) / (Real.log m) ^ ((1 : ℝ) / 3) ≤
      ((arsGraph N).edgeFinset.card : ℝ) ∧
    ((edgeSums (arsLabel N) (arsGraph N)).card : ℝ) +
        ((edgeProducts (arsLabel N) (arsGraph N)).card : ℝ) ≤
      36 * (m * Real.log m) ^ ((4 : ℝ) / 3) := by
  intro m
  have hN_ge : (5000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hP_ge : (N : ℝ) ^ 4 / (8 * Real.log (N : ℝ)) ≤ ((primeSet N).card : ℝ) :=
    card_primeSet_ge N (by omega)
  have hP_le : ((primeSet N).card : ℝ) ≤ (N : ℝ) ^ 4 := by
    exact_mod_cast card_primeSet_le N
  have hC_ge : (N : ℝ) ^ 2 / 4 ≤ ((coprimePairSet N).card : ℝ) :=
    card_coprimePairSet_ge N (by omega)
  have hC_le : ((coprimePairSet N).card : ℝ) ≤ (N : ℝ) ^ 2 := by
    exact_mod_cast card_coprimePairSet_le N
  have hm_eq : m = ((primeSet N).card : ℝ) * ((coprimePairSet N).card : ℝ) := by
    dsimp [m]
    exact_mod_cast card_arsVertex N
  have hP_pos : 0 < ((primeSet N).card : ℝ) := lt_of_lt_of_le (by positivity) hP_ge
  have hC_pos : 0 < ((coprimePairSet N).card : ℝ) := lt_of_lt_of_le (by positivity) hC_ge
  have hm_lower_log : (N : ℝ) ^ 6 / (32 * Real.log (N : ℝ)) ≤ m := by
    rw [hm_eq]
    have hmul := mul_le_mul hP_ge hC_ge (by positivity) (by positivity)
    calc
      (N : ℝ) ^ 6 / (32 * Real.log (N : ℝ))
        = (N : ℝ) ^ 4 / (8 * Real.log (N : ℝ)) * ((N : ℝ) ^ 2 / 4) := by ring
      _ ≤ ((primeSet N).card : ℝ) * ((coprimePairSet N).card : ℝ) := hmul
  have h32 : 32 * Real.log (N : ℝ) ≤ (N : ℝ) := thirtytwo_log_le_self N hN
  have hm_ge_N5 : (N : ℝ) ^ 5 ≤ m := by
    have h1 : (N : ℝ) ^ 5 ≤ (N : ℝ) ^ 6 / (32 * Real.log (N : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have : (N : ℝ) ^ 5 * (N : ℝ) = (N : ℝ) ^ 6 := by ring
      nlinarith [pow_nonneg hN_pos.le 5]
    linarith
  have hm_le_N6 : m ≤ (N : ℝ) ^ 6 := by
    rw [hm_eq]
    have hmul := mul_le_mul hP_le hC_le (by positivity) (by positivity)
    linarith [show (N : ℝ) ^ 4 * (N : ℝ) ^ 2 = (N : ℝ) ^ 6 by ring]
  have hm_pos : 0 < m := lt_of_lt_of_le (by positivity) hm_ge_N5
  have hm_ge2 : 2 ≤ Fintype.card (ARSVertex N) := by
    have h2 : (2 : ℝ) ≤ (Fintype.card (ARSVertex N) : ℝ) := by
      have : (2 : ℝ) ≤ (N : ℝ) ^ 5 := by
        have hN1 : (2 : ℝ) ≤ (N : ℝ) := by linarith
        nlinarith [pow_nonneg hN_pos.le 2, pow_nonneg hN_pos.le 3]
      linarith
    exact_mod_cast h2
  have hlogm_ge : 5 * Real.log (N : ℝ) ≤ Real.log m := by
    calc
      5 * Real.log (N : ℝ) = Real.log ((N : ℝ) ^ 5) := by rw [Real.log_pow]; ring
      _ ≤ Real.log m := Real.log_le_log (by positivity) hm_ge_N5
  have hlogm_le : Real.log m ≤ 6 * Real.log (N : ℝ) := by
    calc
      Real.log m ≤ Real.log ((N : ℝ) ^ 6) := Real.log_le_log hm_pos hm_le_N6
      _ = 6 * Real.log (N : ℝ) := by rw [Real.log_pow]; ring
  have hlogm_pos : 0 < Real.log m := by linarith
  -- Edge lower bound: (2 * |E|)^3 = m^5 * |P| / |C|^2 ≥ m^5 / (8 * log N) ≥ (3 / 4) * (m^5 / log m) / 10
  have hE_eq : 2 * ((arsGraph N).edgeFinset.card : ℝ) =
      ((coprimePairSet N).card : ℝ) * ((primeSet N).card : ℝ) ^ 2 := by
    exact_mod_cast card_edgeFinset_arsGraph N
  have hE_cubed :
      ((1 / 10 : ℝ) * m ^ ((5 : ℝ) / 3) / (Real.log m) ^ ((1 : ℝ) / 3)) ^ 3 ≤
        ((arsGraph N).edgeFinset.card : ℝ) ^ 3 := by
    have hL :
        ((1 / 10 : ℝ) * m ^ ((5 : ℝ) / 3) / (Real.log m) ^ ((1 : ℝ) / 3)) ^ 3 =
          (1 / 1000 : ℝ) * m ^ 5 / Real.log m := by
      rw [div_pow, mul_pow]
      rw [← Real.rpow_natCast (m ^ ((5 : ℝ) / 3)), ← Real.rpow_mul hm_pos.le]
      rw [← Real.rpow_natCast ((Real.log m) ^ ((1 : ℝ) / 3)), ← Real.rpow_mul hlogm_pos.le]
      norm_num
    rw [hL]
    have hE3 : (8 : ℝ) * ((arsGraph N).edgeFinset.card : ℝ) ^ 3 *
        ((coprimePairSet N).card : ℝ) ^ 2 =
        m ^ 5 * ((primeSet N).card : ℝ) := by
      have h2E3 : (2 * ((arsGraph N).edgeFinset.card : ℝ)) ^ 3 =
          8 * ((arsGraph N).edgeFinset.card : ℝ) ^ 3 := by ring
      rw [← h2E3, hE_eq, hm_eq]
      ring
    have hC2_le : ((coprimePairSet N).card : ℝ) ^ 2 ≤ (N : ℝ) ^ 4 := by
      calc
        ((coprimePairSet N).card : ℝ) ^ 2 ≤ ((N : ℝ) ^ 2) ^ 2 :=
          pow_le_pow_left₀ hC_pos.le hC_le 2
        _ = (N : ℝ) ^ 4 := by ring
    have hC2_pos : 0 < ((coprimePairSet N).card : ℝ) ^ 2 := by positivity
    have hstep1 :
        m ^ 5 * ((N : ℝ) ^ 4 / (8 * Real.log (N : ℝ))) ≤
          8 * ((arsGraph N).edgeFinset.card : ℝ) ^ 3 * (N : ℝ) ^ 4 := by
      calc
        m ^ 5 * ((N : ℝ) ^ 4 / (8 * Real.log (N : ℝ)))
          ≤ m ^ 5 * ((primeSet N).card : ℝ) :=
            mul_le_mul_of_nonneg_left hP_ge (by positivity)
        _ = 8 * ((arsGraph N).edgeFinset.card : ℝ) ^ 3 * ((coprimePairSet N).card : ℝ) ^ 2 :=
            hE3.symm
        _ ≤ 8 * ((arsGraph N).edgeFinset.card : ℝ) ^ 3 * (N : ℝ) ^ 4 :=
            mul_le_mul_of_nonneg_left hC2_le (by positivity)
    have hN4_pos : 0 < (N : ℝ) ^ 4 := by positivity
    have hstep2 : m ^ 5 / (64 * Real.log (N : ℝ)) ≤ ((arsGraph N).edgeFinset.card : ℝ) ^ 3 := by
      have hdiv :
          m ^ 5 / (64 * Real.log (N : ℝ)) * (8 * (N : ℝ) ^ 4) =
            m ^ 5 * ((N : ℝ) ^ 4 / (8 * Real.log (N : ℝ))) := by
        field_simp [hlogN_pos.ne']
        ring
      have hmul_le :
          m ^ 5 / (64 * Real.log (N : ℝ)) * (8 * (N : ℝ) ^ 4) ≤
            ((arsGraph N).edgeFinset.card : ℝ) ^ 3 * (8 * (N : ℝ) ^ 4) := by
        linarith
      exact le_of_mul_le_mul_right hmul_le (by positivity)
    have hstep3 : (1 / 1000 : ℝ) * m ^ 5 / Real.log m ≤ m ^ 5 / (64 * Real.log (N : ℝ)) := by
      rw [div_le_div_iff₀ hlogm_pos (by positivity)]
      have hm5_nonneg : 0 ≤ m ^ 5 := by positivity
      have hcoef : (1 / 1000 : ℝ) * (64 * Real.log (N : ℝ)) ≤ Real.log m := by linarith
      nlinarith
    exact le_trans hstep3 hstep2
  have hE_bound :
      (1 / 10 : ℝ) * m ^ ((5 : ℝ) / 3) / (Real.log m) ^ ((1 : ℝ) / 3) ≤
        ((arsGraph N).edgeFinset.card : ℝ) := by
    by_contra hlt
    push Not at hlt
    have h1 : ((arsGraph N).edgeFinset.card : ℝ) ^ 3 <
        ((1 / 10 : ℝ) * m ^ ((5 : ℝ) / 3) / (Real.log m) ^ ((1 : ℝ) / 3)) ^ 3 :=
      pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
    linarith
  -- Sum + Product upper bound: 3 * N^8 ≤ 36 * (m * log m)^{4/3}
  have hSP_nat :
      (edgeSums (arsLabel N) (arsGraph N)).card + (edgeProducts (arsLabel N) (arsGraph N)).card ≤
        3 * N ^ 8 := by
    have hs := card_edgeSums_arsGraph_le N
    have hp := card_edgeProducts_arsGraph_le N
    omega
  have hSP_real :
      ((edgeSums (arsLabel N) (arsGraph N)).card : ℝ) +
          ((edgeProducts (arsLabel N) (arsGraph N)).card : ℝ) ≤
        3 * (N : ℝ) ^ 8 := by
    exact_mod_cast hSP_nat
  have hmlog_ge : (5 / 32 : ℝ) * (N : ℝ) ^ 6 ≤ m * Real.log m := by
    calc
      (5 / 32 : ℝ) * (N : ℝ) ^ 6
        = (N : ℝ) ^ 6 / (32 * Real.log (N : ℝ)) * (5 * Real.log (N : ℝ)) := by
            field_simp [hlogN_pos.ne']
      _ ≤ m * Real.log m := mul_le_mul hm_lower_log hlogm_ge (by positivity) (by positivity)
  have hSP_cubed : (3 * (N : ℝ) ^ 8) ^ 3 ≤ (36 * (m * Real.log m) ^ ((4 : ℝ) / 3)) ^ 3 := by
    have hR : (36 * (m * Real.log m) ^ ((4 : ℝ) / 3)) ^ 3 = 36 ^ 3 * (m * Real.log m) ^ 4 := by
      rw [mul_pow, ← Real.rpow_natCast ((m * Real.log m) ^ ((4 : ℝ) / 3)),
        ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hR]
    have h4 : ((5 / 32 : ℝ) * (N : ℝ) ^ 6) ^ 4 ≤ (m * Real.log m) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hmlog_ge 4
    have hN24_nonneg : 0 ≤ (N : ℝ) ^ 24 := by positivity
    have hpowL : (3 * (N : ℝ) ^ 8) ^ 3 = 27 * (N : ℝ) ^ 24 := by ring
    have hpowR : ((5 / 32 : ℝ) * (N : ℝ) ^ 6) ^ 4 = (625 / 1048576 : ℝ) * (N : ℝ) ^ 24 := by ring
    rw [hpowL]
    rw [hpowR] at h4
    -- 36^3 * (625 / 1048576) = 46656 * 625 / 1048576 = 29160000 / 1048576 > 27.8 > 27
    nlinarith
  have hSP_bound :
      ((edgeSums (arsLabel N) (arsGraph N)).card : ℝ) +
          ((edgeProducts (arsLabel N) (arsGraph N)).card : ℝ) ≤
        36 * (m * Real.log m) ^ ((4 : ℝ) / 3) := by
    have h3N8 : 3 * (N : ℝ) ^ 8 ≤ 36 * (m * Real.log m) ^ ((4 : ℝ) / 3) := by
      by_contra hlt
      push Not at hlt
      have h1 : (36 * (m * Real.log m) ^ ((4 : ℝ) / 3)) ^ 3 < (3 * (N : ℝ) ^ 8) ^ 3 :=
        pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
      linarith
    exact le_trans hSP_real h3N8
  exact ⟨hm_ge_N5, hm_le_N6, hm_ge2, hE_bound, hSP_bound⟩

/-- **Alon–Ruzsa–Solymosi (2020), Theorem 3**: For arbitrarily large `m₀`, there exist a
finite set `V` of positive integers (`m = |V| ≥ m₀`) and a simple graph `G` on `V` with
`Ω(m^{5/3} / (log m)^{1/3})` edges such that
`|A +_G A| + |A ·_G A| = O((m log m)^{4/3})`. -/
theorem ars_theorem_3 :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ m₀ : ℕ, ∃ (V : Type) (_ : Fintype V) (a : V ↪ ℕ), (∀ v, 0 < a v) ∧
        ∃ (G : SimpleGraph V) (_ : DecidableRel G.Adj),
          m₀ ≤ Fintype.card V ∧
          2 ≤ Fintype.card V ∧
          c₁ * (Fintype.card V : ℝ) ^ ((5 : ℝ) / 3) /
              (Real.log (Fintype.card V : ℝ)) ^ ((1 : ℝ) / 3) ≤
            (G.edgeFinset.card : ℝ) ∧
          ((edgeSums a G).card : ℝ) + ((edgeProducts a G).card : ℝ) ≤
            c₂ * ((Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ)) ^ ((4 : ℝ) / 3) := by
  refine ⟨1 / 10, 36, by norm_num, by norm_num, ?_⟩
  intro m₀
  let N := max m₀ 5000
  have hN : 5000 ≤ N := le_max_right m₀ 5000
  have hNm₀ : m₀ ≤ N := le_max_left m₀ 5000
  obtain ⟨hm_ge_N5, _, hm_ge2, hE_bound, hSP_bound⟩ := ars_scale_bounds N hN
  refine ⟨ARSVertex N, inferInstance, arsLabel N, arsLabelFun_pos N,
    arsGraph N, inferInstance, ?_, hm_ge2, hE_bound, hSP_bound⟩
  have hN_le_N5 : (N : ℝ) ≤ (N : ℝ) ^ 5 := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
      have : 1 ≤ N := by omega
      exact_mod_cast this
    have : (1 : ℝ) ≤ (N : ℝ) ^ 4 := one_le_pow₀ hN1
    nlinarith
  have hm₀_le : (m₀ : ℝ) ≤ (Fintype.card (ARSVertex N) : ℝ) := by
    have hm₀R : (m₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNm₀
    linarith
  exact_mod_cast hm₀_le

/-- **Disproof of the Strong Erdős–Szemerédi Conjecture for positive integers**
(Erdős Problem #808 / JSP-000665, matching `Erdos808.erdos_808.variants.positive`). -/
theorem erdos_808_positive :
    ¬ ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε →
      ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] (a : V ↪ ℕ), (∀ v, 0 < a v) →
        ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
          n₀ ≤ Fintype.card V →
          (Fintype.card V : ℝ) ^ (1 + c) ≤ (G.edgeFinset.card : ℝ) →
          (Fintype.card V : ℝ) ^ (1 + c - ε) ≤
            max ((edgeSums a G).card : ℝ) ((edgeProducts a G).card : ℝ) := by
  intro hconj
  obtain ⟨n₀, hn₀⟩ := hconj (1 / 2) (by norm_num) (1 / 12) (by norm_num)
  obtain ⟨c₁, c₂, hc₁, hc₂, hars⟩ := ars_theorem_3
  -- Pick threshold M large enough that both asymptotic inequalities fire at c = 1/2, ε = 1/12.
  -- Using log m ≤ 48 * m^(1/48), we get:
  --   c₁ * m^(5/3) / (log m)^(1/3) ≥ c₁ / 48^(1/3) * m^(5/3 - 1/144) ≥ m^(3/2)
  --   c₂ * (m * log m)^(4/3) ≤ c₂ * 48^(4/3) * m^(4/3 + 1/36) < m^(17/12)
  -- Since 5/3 - 1/144 - 3/2 = 23/144 > 1/18 and 17/12 - (4/3 + 1/36) = 1/18,
  -- it suffices that m^(1/18) > max (48 / c₁) (36 * 48^2 + 1) + 1.
  let B : ℝ := max (48 / c₁) (c₂ * 48 ^ 2) + 1
  have hB_pos : 0 < B := by positivity
  obtain ⟨M, hM⟩ := exists_nat_gt (B ^ 18)
  let m₀ := max (max n₀ M) 2
  obtain ⟨V, instF, a, ha_pos, G, instD, hm_ge_m₀, hm_ge2, hE, hSP⟩ := hars m₀
  let m : ℝ := (Fintype.card V : ℝ)
  have hm_ge_n₀ : n₀ ≤ Fintype.card V := le_trans (le_trans (le_max_left n₀ M) (le_max_left _ 2)) hm_ge_m₀
  have hm_ge_M : M ≤ Fintype.card V := le_trans (le_trans (le_max_right n₀ M) (le_max_left _ 2)) hm_ge_m₀
  have hm_ge2R : (2 : ℝ) ≤ m := by
    dsimp [m]
    exact_mod_cast hm_ge2
  have hm_pos : 0 < m := by linarith only [hm_ge2R]
  have hm_gt_B18 : B ^ 18 < m := by
    have hM_le : (M : ℝ) ≤ m := by
      dsimp [m]
      exact_mod_cast hm_ge_M
    exact lt_of_lt_of_le hM hM_le
  have hB_lt_m18 : B < m ^ ((1 : ℝ) / 18) := by
    have hpow : (B ^ 18) ^ ((1 : ℝ) / 18) < m ^ ((1 : ℝ) / 18) :=
      Real.rpow_lt_rpow (by positivity) hm_gt_B18 (by norm_num)
    have hB18 : (B ^ 18) ^ ((1 : ℝ) / 18) = B := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hB_pos.le]
      norm_num
    linarith only [hpow, hB18]
  have hlogm_pos : 0 < Real.log m := Real.log_pos (by linarith only [hm_ge2R])
  have hlogm_le : Real.log m ≤ 48 * m ^ ((1 : ℝ) / 48) := by
    have h1 := log_le_rpow_div_self hm_pos (α := (1 : ℝ) / 48) (by norm_num)
    have h2 : m ^ ((1 : ℝ) / 48) / ((1 : ℝ) / 48) = 48 * m ^ ((1 : ℝ) / 48) := by ring
    linarith only [h1, h2]
  have hm_ge1 : (1 : ℝ) ≤ m := by linarith only [hm_ge2R]
  -- Edge lower bound: m^(1 + 1/2) ≤ |E(G)|
  have hE_ge : m ^ (1 + (1 : ℝ) / 2) ≤ (G.edgeFinset.card : ℝ) := by
    have hlog_pow : (Real.log m) ^ ((1 : ℝ) / 3) ≤ 48 * m ^ ((1 : ℝ) / 144) := by
      calc
        (Real.log m) ^ ((1 : ℝ) / 3)
          ≤ (48 * m ^ ((1 : ℝ) / 48)) ^ ((1 : ℝ) / 3) :=
            Real.rpow_le_rpow hlogm_pos.le hlogm_le (by norm_num)
        _ = (48 : ℝ) ^ ((1 : ℝ) / 3) * (m ^ ((1 : ℝ) / 48)) ^ ((1 : ℝ) / 3) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ 48 * m ^ ((1 : ℝ) / 144) := by
            rw [← Real.rpow_mul hm_pos.le]
            have h48 : (48 : ℝ) ^ ((1 : ℝ) / 3) ≤ 48 := by
              calc
                (48 : ℝ) ^ ((1 : ℝ) / 3) ≤ (48 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                _ = 48 := Real.rpow_one 48
            have hexp : (1 : ℝ) / 48 * ((1 : ℝ) / 3) = 1 / 144 := by norm_num
            rw [hexp]
            exact mul_le_mul_of_nonneg_right h48 (by positivity)
    have h48_lt : 48 / c₁ < m ^ ((1 : ℝ) / 18) := by
      have h1 : 48 / c₁ ≤ max (48 / c₁) (c₂ * 48 ^ 2) := le_max_left _ _
      have h2 : 48 / c₁ < B := by dsimp [B]; linarith only [h1]
      linarith only [h2, hB_lt_m18]
    have hm_exp : m ^ ((1 : ℝ) / 18) ≤ m ^ ((23 : ℝ) / 144) :=
      Real.rpow_le_rpow_of_exponent_le hm_ge1 (by norm_num)
    have hratio : 48 / c₁ ≤ m ^ ((23 : ℝ) / 144) := le_trans h48_lt.le hm_exp
    have hmul_c₁ : 48 * m ^ ((1 : ℝ) / 144) * m ^ (1 + (1 : ℝ) / 2) ≤ c₁ * m ^ ((5 : ℝ) / 3) := by
      have h48c : 48 ≤ c₁ * m ^ ((23 : ℝ) / 144) := by
        have htmp := (div_le_iff₀ hc₁).mp hratio
        linarith only [htmp]
      have hprod : m ^ ((23 : ℝ) / 144) * (m ^ ((1 : ℝ) / 144) * m ^ (1 + (1 : ℝ) / 2)) =
          m ^ ((5 : ℝ) / 3) := by
        rw [← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos]
        congr 1
        norm_num
      calc
        48 * m ^ ((1 : ℝ) / 144) * m ^ (1 + (1 : ℝ) / 2)
          = 48 * (m ^ ((1 : ℝ) / 144) * m ^ (1 + (1 : ℝ) / 2)) := by ring
        _ ≤ (c₁ * m ^ ((23 : ℝ) / 144)) * (m ^ ((1 : ℝ) / 144) * m ^ (1 + (1 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_right h48c (by positivity)
        _ = c₁ * (m ^ ((23 : ℝ) / 144) * (m ^ ((1 : ℝ) / 144) * m ^ (1 + (1 : ℝ) / 2))) := by ring
        _ = c₁ * m ^ ((5 : ℝ) / 3) := by rw [hprod]
    have hdiv_le : m ^ (1 + (1 : ℝ) / 2) ≤
        c₁ * m ^ ((5 : ℝ) / 3) / (Real.log m) ^ ((1 : ℝ) / 3) := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogm_pos _)]
      have hle_left :
          m ^ (1 + (1 : ℝ) / 2) * (Real.log m) ^ ((1 : ℝ) / 3) ≤
            m ^ (1 + (1 : ℝ) / 2) * (48 * m ^ ((1 : ℝ) / 144)) :=
        mul_le_mul_of_nonneg_left hlog_pow (by positivity)
      have hcomm :
          m ^ (1 + (1 : ℝ) / 2) * (48 * m ^ ((1 : ℝ) / 144)) =
            48 * m ^ ((1 : ℝ) / 144) * m ^ (1 + (1 : ℝ) / 2) := by ring
      linarith only [hle_left, hcomm, hmul_c₁]
    exact le_trans hdiv_le hE
  -- Apply the conjectured lower bound
  have hmax_ge :
      m ^ (1 + (1 : ℝ) / 2 - (1 : ℝ) / 12) ≤
        max ((edgeSums a G).card : ℝ) ((edgeProducts a G).card : ℝ) :=
    hn₀ V a ha_pos G hm_ge_n₀ hE_ge
  -- Upper bound on max(|A+_G A|, |A·_G A|) < m^(17/12)
  have hmax_le_sum :
      max ((edgeSums a G).card : ℝ) ((edgeProducts a G).card : ℝ) ≤
        ((edgeSums a G).card : ℝ) + ((edgeProducts a G).card : ℝ) := by
    have h1 : (0 : ℝ) ≤ ((edgeSums a G).card : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ ((edgeProducts a G).card : ℝ) := Nat.cast_nonneg _
    exact max_le (by linarith only [h2]) (by linarith only [h1])
  have hSP_lt :
      c₂ * (m * Real.log m) ^ ((4 : ℝ) / 3) < m ^ (1 + (1 : ℝ) / 2 - (1 : ℝ) / 12) := by
    have hmlog_pow :
        (m * Real.log m) ^ ((4 : ℝ) / 3) ≤ 48 ^ 2 * m ^ ((49 : ℝ) / 36) := by
      have hbase : m * Real.log m ≤ 48 * m ^ ((49 : ℝ) / 48) := by
        have h1 : m * m ^ ((1 : ℝ) / 48) = m ^ ((49 : ℝ) / 48) := by
          have h1' : m ^ (1 : ℝ) * m ^ ((1 : ℝ) / 48) = m ^ ((49 : ℝ) / 48) := by
            rw [← Real.rpow_add hm_pos]
            congr 1; norm_num
          simpa [Real.rpow_one] using h1'
        calc
          m * Real.log m ≤ m * (48 * m ^ ((1 : ℝ) / 48)) :=
            mul_le_mul_of_nonneg_left hlogm_le hm_pos.le
          _ = 48 * (m * m ^ ((1 : ℝ) / 48)) := by ring
          _ = 48 * m ^ ((49 : ℝ) / 48) := by rw [h1]
      calc
        (m * Real.log m) ^ ((4 : ℝ) / 3)
          ≤ (48 * m ^ ((49 : ℝ) / 48)) ^ ((4 : ℝ) / 3) :=
            Real.rpow_le_rpow (by positivity) hbase (by norm_num)
        _ = (48 : ℝ) ^ ((4 : ℝ) / 3) * (m ^ ((49 : ℝ) / 48)) ^ ((4 : ℝ) / 3) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ 48 ^ 2 * m ^ ((49 : ℝ) / 36) := by
            rw [← Real.rpow_mul hm_pos.le]
            have h48 : (48 : ℝ) ^ ((4 : ℝ) / 3) ≤ 48 ^ 2 := by
              calc
                (48 : ℝ) ^ ((4 : ℝ) / 3) ≤ (48 : ℝ) ^ (2 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                _ = 48 ^ 2 := by norm_num
            have hexp : (49 : ℝ) / 48 * ((4 : ℝ) / 3) = 49 / 36 := by norm_num
            rw [hexp]
            exact mul_le_mul_of_nonneg_right h48 (by positivity)
    have hc2_lt : c₂ * 48 ^ 2 < m ^ ((1 : ℝ) / 18) := by
      have h1 : c₂ * 48 ^ 2 ≤ max (48 / c₁) (c₂ * 48 ^ 2) := le_max_right _ _
      have h2 : c₂ * 48 ^ 2 < B := by dsimp [B]; linarith only [h1]
      linarith only [h2, hB_lt_m18]
    calc
      c₂ * (m * Real.log m) ^ ((4 : ℝ) / 3)
        ≤ c₂ * (48 ^ 2 * m ^ ((49 : ℝ) / 36)) :=
          mul_le_mul_of_nonneg_left hmlog_pow hc₂.le
      _ = (c₂ * 48 ^ 2) * m ^ ((49 : ℝ) / 36) := by ring
      _ < m ^ ((1 : ℝ) / 18) * m ^ ((49 : ℝ) / 36) :=
          mul_lt_mul_of_pos_right hc2_lt (Real.rpow_pos_of_pos hm_pos _)
      _ = m ^ (1 + (1 : ℝ) / 2 - (1 : ℝ) / 12) := by
          rw [← Real.rpow_add hm_pos]
          congr 1
          norm_num
  exact not_le_of_gt (lt_of_le_of_lt (le_trans hmax_le_sum hSP) hSP_lt) hmax_ge

/-- **Disproof of the Strong Erdős–Szemerédi Conjecture**
(Erdős Problem #808 / JSP-000665, matching `Erdos808.erdos_808`). -/
theorem erdos_808 :
    ¬ ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε →
      ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] (a : V ↪ ℕ),
        ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
          n₀ ≤ Fintype.card V →
          (Fintype.card V : ℝ) ^ (1 + c) ≤ (G.edgeFinset.card : ℝ) →
          (Fintype.card V : ℝ) ^ (1 + c - ε) ≤
            max ((edgeSums a G).card : ℝ) ((edgeProducts a G).card : ℝ) := by
  intro hconj
  apply erdos_808_positive
  intro c hc ε hε
  obtain ⟨n₀, hn₀⟩ := hconj c hc ε hε
  exact ⟨n₀, fun V _ a _ G _ hcard hedge => hn₀ V a G hcard hedge⟩

end JSP000665
