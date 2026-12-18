module

public import JSP000665.Defs
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic

/-!
# JSP-000665 / Erdős Problem #808: Alon–Ruzsa–Solymosi Construction

Explicit positive-integer counterexample family `(ARSVertex N, arsLabel N, arsGraph N)`
following Alon, Ruzsa, and Solymosi [ARS20, Theorem 3] (`arXiv:1802.06405`),
realizing vertices of the form $p \cdot w \cdot (N! / v)$ for primes $p \in (N, N^4]$
and coprime distinct pairs $(v, w) \in \{1, \dots, N\}^2$, with edges connecting
$(p_1, v, w)$ and $(p_2, w, v)$.

All counts are proved unconditionally from Mathlib's Chebyshev lower bound (`Chebyshev.pi_ge`)
and elementary telescoping sums.
-/

@[expose] public section

namespace JSP000665

open Finset Nat

/-- The finite set of primes in the interval `(N, N^4]`. -/
def primeSet (N : ℕ) : Finset ℕ :=
  (Finset.Ioc N (N ^ 4)).filter Nat.Prime

/-- The finite set of ordered pairs `(v, w)` of distinct coprime integers in `[1, N]`. -/
def coprimePairSet (N : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter fun vw => vw.1.Coprime vw.2 ∧ vw.1 ≠ vw.2

/-- Upper bound on the prime set cardinality. -/
lemma card_primeSet_le (N : ℕ) : (primeSet N).card ≤ N ^ 4 := by
  calc
    (primeSet N).card ≤ (Finset.Ioc N (N ^ 4)).card := Finset.card_filter_le _ _
    _ = N ^ 4 - N := Nat.card_Ioc N (N ^ 4)
    _ ≤ N ^ 4 := Nat.sub_le _ _

/-- Upper bound on the coprime pair set cardinality. -/
lemma card_coprimePairSet_le (N : ℕ) : (coprimePairSet N).card ≤ N ^ 2 := by
  calc
    (coprimePairSet N).card ≤ ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).card :=
      Finset.card_filter_le _ _
    _ = N * N := by simp [Nat.card_Icc]
    _ = N ^ 2 := (sq N).symm

/-- Relation between `(primeSet N).card` and `Nat.primeCounting`. -/
lemma primeCounting_le_card_primeSet_add (N : ℕ) :
    Nat.primeCounting (N ^ 4) ≤ (primeSet N).card + N := by
  have hsub :
      (Finset.Icc 1 (N ^ 4)).filter Nat.Prime ⊆
        primeSet N ∪ Finset.Icc 1 N := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    rw [Finset.mem_union]
    by_cases hle : p ≤ N
    · right
      exact Finset.mem_Icc.mpr ⟨hp.1.1, hle⟩
    · left
      rw [primeSet, Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨⟨Nat.lt_of_not_ge hle, hp.1.2⟩, hp.2⟩
  have hpc : Nat.primeCounting (N ^ 4) = ((Finset.Icc 1 (N ^ 4)).filter Nat.Prime).card := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨hlt, hp⟩
      exact ⟨⟨hp.one_le, Nat.lt_succ_iff.mp hlt⟩, hp⟩
    · rintro ⟨⟨_, hle⟩, hp⟩
      exact ⟨Nat.lt_succ_of_le hle, hp⟩
  rw [hpc]
  calc
    ((Finset.Icc 1 (N ^ 4)).filter Nat.Prime).card
      ≤ (primeSet N ∪ Finset.Icc 1 N).card := Finset.card_le_card hsub
    _ ≤ (primeSet N).card + (Finset.Icc 1 N).card := Finset.card_union_le _ _
    _ = (primeSet N).card + N := by simp [Nat.card_Icc]

/-- Elementary Chebyshev lower bound: for `N ≥ 10`,
`N^4 / (8 * log N) ≤ (primeSet N).card`. -/
lemma card_primeSet_ge (N : ℕ) (hN : 10 ≤ N) :
    (N : ℝ) ^ 4 / (8 * Real.log N) ≤ ((primeSet N).card : ℝ) := by
  have hN_pos : (0 : ℝ) < N := by positivity
  have hN_ge : (10 : ℝ) ≤ N := by exact_mod_cast hN
  have hlogN_pos : 0 < Real.log N := Real.log_pos (by linarith)
  have hlogN_le : Real.log N ≤ N := le_trans (Real.log_le_sub_one_of_pos hN_pos) (by linarith)
  have hpi := Chebyshev.pi_ge (N ^ 4)
  have hcount : (Nat.primeCounting (N ^ 4) : ℝ) ≤ ((primeSet N).card : ℝ) + N := by
    exact_mod_cast primeCounting_le_card_primeSet_add N
  have hlog4 : Real.log ((N ^ 4 : ℕ) : ℝ) = 4 * Real.log N := by
    rw [Nat.cast_pow, Real.log_pow]
    ring
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hN2 : (100 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have hN3 : (1000 : ℝ) ≤ (N : ℝ) ^ 3 := by nlinarith
  have hN4 : (10000 : ℝ) ≤ (N : ℝ) ^ 4 := by nlinarith
  -- Upper bound: log(N^4 + 1) ≤ 5 * log N since N^4 + 1 ≤ N^5
  have hlog_succ : Real.log (((N ^ 4 : ℕ) : ℝ) + 1) ≤ 5 * Real.log N := by
    have hle1 : ((N ^ 4 : ℕ) : ℝ) + 1 ≤ (N : ℝ) ^ 5 := by
      rw [Nat.cast_pow]
      have h5 : (N : ℝ) ^ 5 = (N : ℝ) * (N : ℝ) ^ 4 := by ring
      nlinarith
    calc
      Real.log (((N ^ 4 : ℕ) : ℝ) + 1) ≤ Real.log ((N : ℝ) ^ 5) :=
        Real.log_le_log (by positivity) hle1
      _ = 5 * Real.log N := by rw [Real.log_pow]; ring
  -- Bound the two error terms by 0.05 * N^4 each
  have herr1 : 5 * Real.log N ≤ 0.05 * (N : ℝ) ^ 4 := by nlinarith
  have herr2 : (N : ℝ) * (4 * Real.log N) ≤ 0.05 * (N : ℝ) ^ 4 := by
    have h1 : (N : ℝ) * (4 * Real.log N) ≤ 4 * (N : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hnum : (N : ℝ) ^ 4 / 2 + (N : ℝ) * (4 * Real.log N) ≤
      (N : ℝ) ^ 4 * Real.log 2 - Real.log (((N ^ 4 : ℕ) : ℝ) + 1) := by
    nlinarith
  have h4pos : (0 : ℝ) < 4 * Real.log N := by positivity
  have hdiv :
      (N : ℝ) ^ 4 / (8 * Real.log N) + N ≤
        (((N ^ 4 : ℕ) : ℝ) * Real.log 2 - Real.log (((N ^ 4 : ℕ) : ℝ) + 1)) /
            Real.log ((N ^ 4 : ℕ) : ℝ) := by
    rw [hlog4, le_div_iff₀ h4pos]
    have hmul :
        ((N : ℝ) ^ 4 / (8 * Real.log N) + (N : ℝ)) * (4 * Real.log N) =
          (N : ℝ) ^ 4 / 2 + (N : ℝ) * (4 * Real.log N) := by
      field_simp [hlogN_pos.ne']
      ring
    rw [Nat.cast_pow] at hnum ⊢
    linarith
  linarith

/-- Telescoping bound: `∑ d ∈ Icc 4 N, (1 : ℝ) / (d : ℝ)^2 ≤ 1 / 3`. -/
lemma sum_inv_sq_Icc_four_le (N : ℕ) :
    ∑ d ∈ Finset.Icc 4 N, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 1 / 3 := by
  have hterm : ∀ d ∈ Finset.Icc 4 N,
      (1 : ℝ) / (d : ℝ) ^ 2 ≤ 1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ) := by
    intro d hd
    rw [Finset.mem_Icc] at hd
    have hd1 : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by
      have : 1 ≤ d - 1 := by omega
      exact_mod_cast this
    have hd0 : (0 : ℝ) < (d : ℝ) := by
      have : 1 ≤ d := by omega
      exact_mod_cast this
    have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hcast]
    have hsub : 1 / ((d : ℝ) - 1) - 1 / (d : ℝ) = 1 / (((d : ℝ) - 1) * (d : ℝ)) := by
      field_simp [hd0.ne', (show (d : ℝ) - 1 ≠ 0 by linarith [hcast])]
      ring
    rw [hsub, one_div_le_one_div (by positivity) (by nlinarith [hcast])]
    nlinarith
  calc
    ∑ d ∈ Finset.Icc 4 N, (1 : ℝ) / (d : ℝ) ^ 2
      ≤ ∑ d ∈ Finset.Icc 4 N, (1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ)) :=
        Finset.sum_le_sum hterm
    _ ≤ 1 / 3 := by
      by_cases hlt : N < 4
      · have hemp : Finset.Icc 4 N = ∅ := Finset.Icc_eq_empty (by omega)
        simp [hemp]
      · push Not at hlt
        have htele : ∀ M : ℕ, 4 ≤ M →
            ∑ d ∈ Finset.Icc 4 M, (1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ)) = 1 / 3 - 1 / (M : ℝ) := by
          intro M hM
          induction M, hM using Nat.le_induction with
          | base => norm_num
          | succ m hm ih =>
            have hIcc : Finset.Icc 4 (m + 1) = insert (m + 1) (Finset.Icc 4 m) := by
              ext x
              simp only [Finset.mem_Icc, Finset.mem_insert]
              omega
            have hnotmem : m + 1 ∉ Finset.Icc 4 m := by
              simp only [Finset.mem_Icc]
              omega
            rw [hIcc, Finset.sum_insert hnotmem, ih]
            simp only [Nat.add_sub_cancel]
            ring
        rw [htele N hlt]
        have hNpos : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
        linarith

/-- Telescoping bound: `∑ d ∈ Icc 2 N, (1 : ℝ) / (d : ℝ)^2 ≤ 25 / 36`. -/
lemma sum_inv_sq_Icc_two_le (N : ℕ) :
    ∑ d ∈ Finset.Icc 2 N, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 25 / 36 := by
  by_cases hN : N < 4
  · interval_cases N
    · simp; norm_num
    · simp; norm_num
    · norm_num
    · have h23 : Finset.Icc 2 3 = {2, 3} := by decide
      rw [h23]
      norm_num
  · push Not at hN
    have hsplit : Finset.Icc 2 N = insert 2 (insert 3 (Finset.Icc 4 N)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have h2 : (2 : ℕ) ∉ insert 3 (Finset.Icc 4 N) := by simp
    have h3 : (3 : ℕ) ∉ Finset.Icc 4 N := by simp
    rw [hsplit, Finset.sum_insert h2, Finset.sum_insert h3]
    have h4 := sum_inv_sq_Icc_four_le N
    norm_num at h4 ⊢
    linarith

/-- Elementary lower bound on the number of distinct coprime pairs in `[1, N]^2`:
for `5 ≤ N`, `(N : ℝ)^2 / 4 ≤ (coprimePairSet N).card`. -/
lemma card_coprimePairSet_ge (N : ℕ) (hN : 5 ≤ N) :
    (N : ℝ) ^ 2 / 4 ≤ ((coprimePairSet N).card : ℝ) := by
  let S := (Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)
  let bad := S.filter fun vw => ¬ (vw.1.Coprime vw.2 ∧ vw.1 ≠ vw.2)
  have hpart : (coprimePairSet N).card + bad.card = S.card :=
    Finset.card_filter_add_card_filter_not (s := S)
      (p := fun vw => vw.1.Coprime vw.2 ∧ vw.1 ≠ vw.2)
  have hScard : S.card = N ^ 2 := by
    simp [S, Nat.card_Icc, sq]
  let multSet (d : ℕ) : Finset (ℕ × ℕ) := S.filter fun vw => d ∣ vw.1 ∧ d ∣ vw.2
  have hbad_sub : bad ⊆ insert (1, 1) ((Finset.Icc 2 N).biUnion multSet) := by
    intro vw hvw
    rw [Finset.mem_filter] at hvw
    rcases hvw with ⟨hmem, hneg⟩
    rw [Finset.mem_insert, Finset.mem_biUnion]
    by_cases hcop : vw.1.Coprime vw.2
    · have heq : vw.1 = vw.2 := by
        by_contra hne
        exact hneg ⟨hcop, hne⟩
      have h2 : vw.2 = 1 := by
        rw [heq] at hcop
        simpa [Nat.Coprime] using hcop
      have h1 : vw.1 = 1 := heq.trans h2
      left
      exact Prod.ext h1 h2
    · right
      let d := Nat.gcd vw.1 vw.2
      have hd_ne1 : d ≠ 1 := hcop
      have h1le : 1 ≤ vw.1 ∧ vw.1 ≤ N := Finset.mem_Icc.mp (Finset.mem_product.mp hmem).1
      have h2le : 1 ≤ vw.2 ∧ vw.2 ≤ N := Finset.mem_Icc.mp (Finset.mem_product.mp hmem).2
      have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left vw.2 (by omega)
      have hd_ge2 : 2 ≤ d := by omega
      have hd_leN : d ≤ N := le_trans (Nat.gcd_le_left vw.2 (by omega)) h1le.2
      refine ⟨d, Finset.mem_Icc.mpr ⟨hd_ge2, hd_leN⟩, ?_⟩
      rw [Finset.mem_filter]
      exact ⟨hmem, Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _⟩
  have hmult_card : ∀ d ∈ Finset.Icc 2 N, (multSet d).card ≤ (N / d) ^ 2 := by
    intro d hd
    rw [Finset.mem_Icc] at hd
    have hsub : multSet d ⊆
        ((Finset.Icc 1 (N / d)) ×ˢ (Finset.Icc 1 (N / d))).image (fun xy => (d * xy.1, d * xy.2)) := by
      intro vw hvw
      rw [Finset.mem_filter] at hvw
      rcases hvw with ⟨hmem, ⟨a, ha⟩, ⟨b, hb⟩⟩
      have h1 := Finset.mem_Icc.mp (Finset.mem_product.mp hmem).1
      have h2 := Finset.mem_Icc.mp (Finset.mem_product.mp hmem).2
      rw [Finset.mem_image]
      refine ⟨(a, b), ?_, by ext <;> simp [ha, hb]⟩
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      have ha_pos : 1 ≤ a := by
        by_contra h0
        have : a = 0 := by omega
        subst this
        omega
      have hb_pos : 1 ≤ b := by
        by_contra h0
        have : b = 0 := by omega
        subst this
        omega
      have ha_le : a ≤ N / d := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; omega)
      have hb_le : b ≤ N / d := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; omega)
      exact ⟨⟨ha_pos, ha_le⟩, ⟨hb_pos, hb_le⟩⟩
    calc
      (multSet d).card ≤ (((Finset.Icc 1 (N / d)) ×ˢ (Finset.Icc 1 (N / d))).image _).card :=
        Finset.card_le_card hsub
      _ ≤ ((Finset.Icc 1 (N / d)) ×ˢ (Finset.Icc 1 (N / d))).card := Finset.card_image_le
      _ = (N / d) ^ 2 := by simp [Nat.card_Icc, sq]
  have hbad_le : bad.card ≤ 1 + ∑ d ∈ Finset.Icc 2 N, (N / d) ^ 2 := by
    calc
      bad.card ≤ (insert (1, 1) ((Finset.Icc 2 N).biUnion multSet)).card :=
        Finset.card_le_card hbad_sub
      _ ≤ 1 + ((Finset.Icc 2 N).biUnion multSet).card := by
        simpa [add_comm] using Finset.card_insert_le (1, 1) ((Finset.Icc 2 N).biUnion multSet)
      _ ≤ 1 + ∑ d ∈ Finset.Icc 2 N, (multSet d).card :=
        Nat.add_le_add_left Finset.card_biUnion_le 1
      _ ≤ 1 + ∑ d ∈ Finset.Icc 2 N, (N / d) ^ 2 :=
        Nat.add_le_add_left (Finset.sum_le_sum hmult_card) 1
  have hbad_real : (bad.card : ℝ) ≤ 1 + (25 / 36 : ℝ) * (N : ℝ) ^ 2 := by
    have h1 : (bad.card : ℝ) ≤ 1 + ∑ d ∈ Finset.Icc 2 N, ((N / d : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast hbad_le
    have h2 : ∑ d ∈ Finset.Icc 2 N, ((N / d : ℕ) : ℝ) ^ 2 ≤
        (N : ℝ) ^ 2 * ∑ d ∈ Finset.Icc 2 N, (1 : ℝ) / (d : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro d hd
      rw [Finset.mem_Icc] at hd
      have hdiv : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := Nat.cast_div_le
      calc
        ((N / d : ℕ) : ℝ) ^ 2 ≤ ((N : ℝ) / (d : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hdiv 2
        _ = (N : ℝ) ^ 2 * (1 / (d : ℝ) ^ 2) := by ring
    have h3 := sum_inv_sq_Icc_two_le N
    nlinarith [sq_nonneg (N : ℝ)]
  have hpartR : ((coprimePairSet N).card : ℝ) + (bad.card : ℝ) = (N : ℝ) ^ 2 := by
    have : (coprimePairSet N).card + bad.card = N ^ 2 := by rw [hpart, hScard]
    exact_mod_cast this
  have hN5 : (5 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  nlinarith

/-- Vertex type for the ARS construction at scale `N`: elements of
`primeSet N ×ˢ coprimePairSet N`, carrying an automatic `Fintype` instance. -/
abbrev ARSVertex (N : ℕ) : Type :=
  ↥(primeSet N ×ˢ coprimePairSet N)

/-- Positive integer label attached to vertex `(p, (v, w))`:
`p * w * (N! / v)`, corresponding to clearing denominators from `(p * w) / v` by `N!`. -/
def arsLabelFun (N : ℕ) (x : ARSVertex N) : ℕ :=
  x.1.1 * x.1.2.2 * (N ! / x.1.2.1)

lemma arsLabelFun_pos (N : ℕ) (x : ARSVertex N) : 0 < arsLabelFun N x := by
  rcases x with ⟨⟨p, v, w⟩, hx⟩
  rw [Finset.mem_product] at hx
  rcases hx with ⟨hp, hvw⟩
  rw [primeSet, Finset.mem_filter, Finset.mem_Ioc] at hp
  rw [coprimePairSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hvw
  dsimp only at hvw
  have hp_pos : 0 < p := hp.2.pos
  have hw_pos : 0 < w := by omega
  have hv_dvd : v ∣ N ! := Nat.dvd_factorial (by omega) hvw.1.1.2
  have hdiv_pos : 0 < N ! / v := Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos N) hv_dvd) (by omega)
  exact Nat.mul_pos (Nat.mul_pos hp_pos hw_pos) hdiv_pos

lemma arsLabelFun_injective (N : ℕ) : Function.Injective (arsLabelFun N) := by
  rintro ⟨⟨p₁, v₁, w₁⟩, hx₁⟩ ⟨⟨p₂, v₂, w₂⟩, hx₂⟩ heq
  simp only [arsLabelFun] at heq
  rw [Finset.mem_product] at hx₁ hx₂
  rcases hx₁ with ⟨hp₁, hvw₁⟩
  rcases hx₂ with ⟨hp₂, hvw₂⟩
  rw [primeSet, Finset.mem_filter, Finset.mem_Ioc] at hp₁ hp₂
  rw [coprimePairSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hvw₁ hvw₂
  dsimp only at hvw₁ hvw₂
  have hv₁_dvd : v₁ ∣ N ! := Nat.dvd_factorial (by omega) hvw₁.1.1.2
  have hv₂_dvd : v₂ ∣ N ! := Nat.dvd_factorial (by omega) hvw₂.1.1.2
  have hfac_pos : 0 < N ! := Nat.factorial_pos N
  have hcross : p₁ * w₁ * v₂ = p₂ * w₂ * v₁ := by
    have hmul : (p₁ * w₁ * (N ! / v₁)) * (v₁ * v₂) = (p₂ * w₂ * (N ! / v₂)) * (v₁ * v₂) :=
      congrArg (· * (v₁ * v₂)) heq
    have hL : (p₁ * w₁ * (N ! / v₁)) * (v₁ * v₂) = (p₁ * w₁ * v₂) * N ! := by
      calc
        (p₁ * w₁ * (N ! / v₁)) * (v₁ * v₂)
          = p₁ * w₁ * v₂ * (N ! / v₁ * v₁) := by ring
        _ = (p₁ * w₁ * v₂) * N ! := by rw [Nat.div_mul_cancel hv₁_dvd]
    have hR : (p₂ * w₂ * (N ! / v₂)) * (v₁ * v₂) = (p₂ * w₂ * v₁) * N ! := by
      calc
        (p₂ * w₂ * (N ! / v₂)) * (v₁ * v₂)
          = p₂ * w₂ * v₁ * (N ! / v₂ * v₂) := by ring
        _ = (p₂ * w₂ * v₁) * N ! := by rw [Nat.div_mul_cancel hv₂_dvd]
    rw [hL, hR] at hmul
    exact Nat.eq_of_mul_eq_mul_right hfac_pos hmul
  have hp₁_dvd_rhs : p₁ ∣ p₂ * w₂ * v₁ := ⟨w₁ * v₂, by linarith⟩
  have hp₁_not_v₁ : ¬ p₁ ∣ v₁ := fun hdvd => by
    have : p₁ ≤ v₁ := Nat.le_of_dvd (by omega) hdvd
    omega
  have hp₁_not_w₂ : ¬ p₁ ∣ w₂ := fun hdvd => by
    have : p₁ ≤ w₂ := Nat.le_of_dvd (by omega) hdvd
    omega
  have hp₁_dvd_p₂w₂ : p₁ ∣ p₂ * w₂ := (hp₁.2.dvd_mul.mp hp₁_dvd_rhs).resolve_right hp₁_not_v₁
  have hp₁_dvd_p₂ : p₁ ∣ p₂ := (hp₁.2.dvd_mul.mp hp₁_dvd_p₂w₂).resolve_right hp₁_not_w₂
  have hp_eq : p₁ = p₂ := (Nat.prime_dvd_prime_iff_eq hp₁.2 hp₂.2).mp hp₁_dvd_p₂
  subst hp_eq
  have hvw_eq : w₁ * v₂ = w₂ * v₁ := by
    have : p₁ * (w₁ * v₂) = p₁ * (w₂ * v₁) := by linarith
    exact Nat.eq_of_mul_eq_mul_left hp₁.2.pos this
  have hv₁_dvd_v₂ : v₁ ∣ v₂ := by
    have : v₁ ∣ w₁ * v₂ := ⟨w₂, by linarith⟩
    exact hvw₁.2.1.dvd_of_dvd_mul_left this
  have hv₂_dvd_v₁ : v₂ ∣ v₁ := by
    have : v₂ ∣ w₂ * v₁ := ⟨w₁, by linarith⟩
    exact hvw₂.2.1.dvd_of_dvd_mul_left this
  have hv_eq : v₁ = v₂ := Nat.dvd_antisymm hv₁_dvd_v₂ hv₂_dvd_v₁
  subst hv_eq
  have hw_eq : w₁ = w₂ := Nat.eq_of_mul_eq_mul_right (by omega) hvw_eq
  subst hw_eq
  rfl

/-- The positive-integer vertex embedding `ARSVertex N ↪ ℕ`. -/
def arsLabel (N : ℕ) : ARSVertex N ↪ ℕ :=
  ⟨arsLabelFun N, arsLabelFun_injective N⟩

/-- The ARS graph on `ARSVertex N`: `(p₁, (v₁, w₁))` is adjacent to `(p₂, (v₂, w₂))`
iff `v₁ = w₂` and `w₁ = v₂`. -/
def arsGraph (N : ℕ) : SimpleGraph (ARSVertex N) where
  Adj x y := x.1.2.1 = y.1.2.2 ∧ x.1.2.2 = y.1.2.1
  symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h2.symm, h1.symm⟩⟩
  loopless := ⟨fun ⟨⟨_, v, w⟩, hx⟩ ⟨h1, _⟩ => by
    rw [Finset.mem_product] at hx
    have hvw := hx.2
    rw [coprimePairSet, Finset.mem_filter] at hvw
    exact hvw.2.2 h1⟩

instance (N : ℕ) : DecidableRel (arsGraph N).Adj := fun x y => by
  unfold arsGraph
  dsimp
  infer_instance

/-- Exact vertex count of `ARSVertex N`. -/
lemma card_arsVertex (N : ℕ) :
    Fintype.card (ARSVertex N) = (primeSet N).card * (coprimePairSet N).card := by
  rw [Fintype.card_coe, Finset.card_product]

/-- Every vertex of `arsGraph N` has degree equal to `(primeSet N).card`. -/
lemma degree_arsGraph (N : ℕ) (x : ARSVertex N) :
    (arsGraph N).degree x = (primeSet N).card := by
  rcases x with ⟨⟨p, v, w⟩, hx⟩
  have hvw : (v, w) ∈ coprimePairSet N := (Finset.mem_product.mp hx).2
  have hswap : (w, v) ∈ coprimePairSet N := by
    rw [coprimePairSet, Finset.mem_filter, Finset.mem_product] at hvw ⊢
    exact ⟨⟨hvw.1.2, hvw.1.1⟩, hvw.2.1.symm, hvw.2.2.symm⟩
  rw [SimpleGraph.degree, ← Fintype.card_coe]
  let f : ↥(primeSet N) → ↥((arsGraph N).neighborFinset ⟨(p, (v, w)), hx⟩) :=
    fun ⟨q, hq⟩ =>
      ⟨⟨(q, (w, v)), Finset.mem_product.mpr ⟨hq, hswap⟩⟩, by
        rw [SimpleGraph.mem_neighborFinset]
        exact ⟨rfl, rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ h
      have hval := congrArg (fun z => z.1.1.1) h
      exact Subtype.ext hval
    · rintro ⟨⟨⟨q, v', w'⟩, hx'⟩, hmem⟩
      rw [SimpleGraph.mem_neighborFinset] at hmem
      rcases hmem with ⟨h1, h2⟩
      dsimp at h1 h2
      have hq : q ∈ primeSet N := (Finset.mem_product.mp hx').1
      refine ⟨⟨q, hq⟩, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      ext <;> simp [f, h1, h2]
  rw [← Fintype.card_coe]
  exact (Fintype.card_of_bijective hf).symm

/-- Exact edge count of `arsGraph N`. -/
lemma card_edgeFinset_arsGraph (N : ℕ) :
    2 * (arsGraph N).edgeFinset.card = (coprimePairSet N).card * (primeSet N).card ^ 2 := by
  have hshake := (arsGraph N).sum_degrees_eq_twice_card_edges
  have hsum : ∑ x : ARSVertex N, (arsGraph N).degree x =
      Fintype.card (ARSVertex N) * (primeSet N).card := by
    simp [degree_arsGraph]
  rw [hsum, card_arsVertex] at hshake
  linarith [sq (primeSet N).card]

/-- Product-set upper bound along `arsGraph N`: at most `N ^ 8` distinct products. -/
lemma card_edgeProducts_arsGraph_le (N : ℕ) :
    (edgeProducts (arsLabel N) (arsGraph N)).card ≤ N ^ 8 := by
  have hsub :
      edgeProducts (arsLabel N) (arsGraph N) ⊆
        (Finset.Icc 1 (N ^ 8)).image (fun t => t * (N !) ^ 2) := by
    intro r hr
    rw [mem_edgeProducts_iff] at hr
    rcases hr with ⟨⟨⟨p₁, v₁, w₁⟩, hx₁⟩, ⟨⟨p₂, v₂, w₂⟩, hx₂⟩, hadj, rfl⟩
    rcases hadj with ⟨h1, h2⟩
    dsimp at h1 h2
    subst h1; subst h2
    rw [Finset.mem_product] at hx₁ hx₂
    rcases hx₁ with ⟨hp₁, hvw₁⟩
    rcases hx₂ with ⟨hp₂, _⟩
    rw [primeSet, Finset.mem_filter, Finset.mem_Ioc] at hp₁ hp₂
    rw [coprimePairSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hvw₁
    dsimp only at hvw₁
    have hv_dvd : v₁ ∣ N ! := Nat.dvd_factorial (by omega) hvw₁.1.1.2
    have hw_dvd : w₁ ∣ N ! := Nat.dvd_factorial (by omega) hvw₁.1.2.2
    rw [Finset.mem_image]
    refine ⟨p₁ * p₂, ?_, ?_⟩
    · rw [Finset.mem_Icc]
      refine ⟨Nat.mul_pos hp₁.2.pos hp₂.2.pos, ?_⟩
      calc
        p₁ * p₂ ≤ N ^ 4 * N ^ 4 := Nat.mul_le_mul hp₁.1.2 hp₂.1.2
        _ = N ^ 8 := by ring
    · simp only [arsLabel, Function.Embedding.coeFn_mk, arsLabelFun]
      calc
        p₁ * p₂ * (N !) ^ 2
          = p₁ * p₂ * (N ! * N !) := by ring
        _ = p₁ * p₂ * ((N ! / v₁ * v₁) * (N ! / w₁ * w₁)) := by
            rw [Nat.div_mul_cancel hv_dvd, Nat.div_mul_cancel hw_dvd]
        _ = p₁ * w₁ * (N ! / v₁) * (p₂ * v₁ * (N ! / w₁)) := by ring
  calc
    (edgeProducts (arsLabel N) (arsGraph N)).card
      ≤ ((Finset.Icc 1 (N ^ 8)).image (fun t => t * (N !) ^ 2)).card := Finset.card_le_card hsub
    _ ≤ (Finset.Icc 1 (N ^ 8)).card := Finset.card_image_le
    _ = N ^ 8 := by simp [Nat.card_Icc]

/-- Sum-set upper bound along `arsGraph N`: at most `2 * N ^ 8` distinct sums. -/
lemma card_edgeSums_arsGraph_le (N : ℕ) :
    (edgeSums (arsLabel N) (arsGraph N)).card ≤ 2 * N ^ 8 := by
  let dom := (Finset.Icc 1 (2 * N ^ 6)) ×ˢ (Finset.Icc 1 (N ^ 2))
  let enc : ℕ × ℕ → ℕ := fun ab => ab.1 * (N !) / ab.2
  have hsub : edgeSums (arsLabel N) (arsGraph N) ⊆ dom.image enc := by
    intro r hr
    rw [mem_edgeSums_iff] at hr
    rcases hr with ⟨⟨⟨p₁, v₁, w₁⟩, hx₁⟩, ⟨⟨p₂, v₂, w₂⟩, hx₂⟩, hadj, rfl⟩
    rcases hadj with ⟨h1, h2⟩
    dsimp at h1 h2
    subst h1; subst h2
    rw [Finset.mem_product] at hx₁ hx₂
    rcases hx₁ with ⟨hp₁, hvw₁⟩
    rcases hx₂ with ⟨hp₂, _⟩
    rw [primeSet, Finset.mem_filter, Finset.mem_Ioc] at hp₁ hp₂
    rw [coprimePairSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hvw₁
    dsimp only at hvw₁
    have hv_dvd : v₁ ∣ N ! := Nat.dvd_factorial (by omega) hvw₁.1.1.2
    have hw_dvd : w₁ ∣ N ! := Nat.dvd_factorial (by omega) hvw₁.1.2.2
    have hvw_pos : 0 < v₁ * w₁ := Nat.mul_pos (by omega) (by omega)
    rw [Finset.mem_image]
    refine ⟨(p₁ * w₁ ^ 2 + p₂ * v₁ ^ 2, v₁ * w₁), ?_, ?_⟩
    · rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      refine ⟨⟨?_, ?_⟩, ⟨hvw_pos, ?_⟩⟩
      · have : 1 ≤ p₁ * w₁ ^ 2 := Nat.mul_pos hp₁.2.pos (pow_pos (by omega) 2)
        omega
      · have h1le : p₁ * w₁ ^ 2 ≤ N ^ 6 := by
          calc
            p₁ * w₁ ^ 2 ≤ N ^ 4 * N ^ 2 :=
              Nat.mul_le_mul hp₁.1.2 (Nat.pow_le_pow_left hvw₁.1.2.2 2)
            _ = N ^ 6 := by ring
        have h2le : p₂ * v₁ ^ 2 ≤ N ^ 6 := by
          calc
            p₂ * v₁ ^ 2 ≤ N ^ 4 * N ^ 2 :=
              Nat.mul_le_mul hp₂.1.2 (Nat.pow_le_pow_left hvw₁.1.1.2 2)
            _ = N ^ 6 := by ring
        omega
      · calc
          v₁ * w₁ ≤ N * N := Nat.mul_le_mul hvw₁.1.1.2 hvw₁.1.2.2
          _ = N ^ 2 := (sq N).symm
    · simp only [enc, arsLabel, Function.Embedding.coeFn_mk, arsLabelFun]
      have hmul :
          (p₁ * w₁ * (N ! / v₁) + p₂ * v₁ * (N ! / w₁)) * (v₁ * w₁) =
            (p₁ * w₁ ^ 2 + p₂ * v₁ ^ 2) * N ! := by
        calc
          (p₁ * w₁ * (N ! / v₁) + p₂ * v₁ * (N ! / w₁)) * (v₁ * w₁)
            = p₁ * w₁ ^ 2 * (N ! / v₁ * v₁) + p₂ * v₁ ^ 2 * (N ! / w₁ * w₁) := by ring
          _ = p₁ * w₁ ^ 2 * N ! + p₂ * v₁ ^ 2 * N ! := by
              rw [Nat.div_mul_cancel hv_dvd, Nat.div_mul_cancel hw_dvd]
          _ = (p₁ * w₁ ^ 2 + p₂ * v₁ ^ 2) * N ! := by ring
      rw [← hmul, Nat.mul_div_cancel _ hvw_pos]
  calc
    (edgeSums (arsLabel N) (arsGraph N)).card ≤ (dom.image enc).card := Finset.card_le_card hsub
    _ ≤ dom.card := Finset.card_image_le
    _ = (2 * N ^ 6) * (N ^ 2) := by simp [dom, Finset.card_product, Nat.card_Icc]
    _ = 2 * N ^ 8 := by ring

end JSP000665
