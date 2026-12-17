import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import SampledClock.Basic
import SampledClock.EhrenfestModel
import SampledClock.EhrenfestMoments

/-!
# All-Population Endpoint Bounds and the Finite Gaussian Information Envelope

Complete, unconditional formalization of:
- Theorem 6.1 (`thm:finite-certificate`, endpoint bounds & `n = 1` equality):
  `B_n(t) ≤ R_n(nt) ≤ H_0(t)` for every `n ≥ 1` and `t > 0`, with
  `R_1(t) = B_1(t) = H_0(t) = 4 t / (e^{4t} - 1)` (Eq. `eq:omegaone`).
- Exact singular-population evaluations (`n = 1, 2, 3`) of `𝔼[Ĥ_2^2]` and the
  `README.md` exact rational witnesses at `p = 1/4`:
  `R_1(t)/t = 4/3`, `R_2(2t)/t = 14/15`, `R_3(3t)/t = 428/627`.
- Positive rational majorant for `n ≥ 4` (Appendix F, Eqs. `eq:gaussian-Q`,
  `eq:gaussian-P`, `eq:gaussian-norm-certificate`, `eq:gaussian-norm-gap`):
  `Q(n, w) > 0`, `P(n, w) < 0`, explicit 3-control bound `𝔼[Ĥ_2^2] ≤ C_n(p) < h d / 2`.
- Theorem 6.2 (`thm:finite-gaussian`, COMPLETE END-TO-END PROOF):
  for every integer `n ≥ 1` and every `t > 0` (`λ = n t`),
  - `B_n(t) ≤ R_n(λ) < g(t) / λ` (Eq. `eq:finite-gaussian-envelope`),
  - `1 ≤ R_n(λ) / B_n(t) < 1 + 2 / (n (e^{4t} - 1)) ≤ 1 + 1 / (2 λ)`
    (Eq. `eq:finite-gaussian-relative`),
  - for `λ ≥ 5`, relative width `< 10%` (`R_n(λ) / B_n(t) < 11/10`),
  - for each fixed `t > 0`, `n t R_n(n t) → g(t)` as `n → ∞`
    (Eq. `eq:finite-gaussian-limit`).

Author: Samuil Petkov.
-/

noncomputable section

namespace SampledClock

open scoped Classical


/-! ### Theorem 6.1: All-population endpoint bounds and `n = 1` equality -/

/-- Theorem 6.1 (`thm:finite-certificate`, endpoint bounds):
for every integer `n ≥ 1` and every `t > 0`, `B_n(t) ≤ R_n(nt) ≤ H_0(t)`. -/
theorem finite_certificate_endpoint_bounds {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    Bn n t ≤ ehrenfestRetained n t ∧ ehrenfestRetained n t ≤ H0 t := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnt_pos : 0 < (n : ℝ) * t := mul_pos hn_pos ht
  have hp0 := pOfTime_pos ht
  have hp1 : pOfTime t < 1 := by linarith [pOfTime_lt_half (t := t)]
  constructor
  · have horth := orthogonal_decomposition_Rn hn ht
    have hcond_nn : 0 ≤ condSqNorm n (pOfTime t) (H2Val (pOfTime t)) :=
      condSqNorm_nonneg n hp0 hp1 (H2Val (pOfTime t))
    have hcoeff_nn : 0 ≤ gammaOfTime t ^ 2 * rOfP (pOfTime t) ^ 2 / dOfNP n (pOfTime t) ^ 2 := by
      positivity
    have hmul : (n : ℝ) * t * Bn n t ≤ (n : ℝ) * t * ehrenfestRetained n t := by
      have hterm := mul_nonneg hcoeff_nn hcond_nn
      linarith
    have := div_le_of_le_mul_pos hnt_pos (by linarith : (n : ℝ) * t * Bn n t ≤ ehrenfestRetained n t * ((n : ℝ) * t))
    have hcancel : (n : ℝ) * t * Bn n t / ((n : ℝ) * t) = Bn n t := by
      have h0 : (n : ℝ) * t ≠ 0 := ne_of_gt hnt_pos
      field_simp
    linarith
  · have hscore := ehrenfest_score_identity hn ht
    have hjensen := condSqNorm_le_configExp_sq n hp0 hp1 (XVal (pOfTime t))
    rw [exp_X_sq] at hjensen
    have hmul_le : (n : ℝ) * t * ehrenfestRetained n t ≤ (n : ℝ) * t * H0 t := by
      calc (n : ℝ) * t * ehrenfestRetained n t
          = gammaOfTime t ^ 2 * condSqNorm n (pOfTime t) (XVal (pOfTime t)) := hscore
        _ ≤ gammaOfTime t ^ 2 * nuOfNP n (pOfTime t) :=
            mul_le_mul_of_nonneg_left hjensen (sq_nonneg _)
        _ = (n : ℝ) * (gammaOfTime t ^ 2 * wOfP (pOfTime t)) := by unfold nuOfNP; ring
        _ = (n : ℝ) * (t * H0 t) := by rw [← H0_eq_gamma_sq_w ht]
        _ = (n : ℝ) * t * H0 t := by ring
    have h1 : ehrenfestRetained n t * ((n : ℝ) * t) ≤ H0 t * ((n : ℝ) * t) := by linarith
    have h2 := div_le_of_le_mul_pos hnt_pos h1
    rw [mul_div_cancel_pos hnt_pos] at h2
    exact h2

/-- For `n = 1`, `H_2(ω) = 0` identically on the support `M ∈ {0, 1}`, hence `𝔼[Ĥ_2^2] = 0`. -/
lemma condSqNorm_H2_n1 (p : ℝ) : condSqNorm 1 p (H2Val p) = 0 := by
  have hH2_zero : ∀ ω : Config 1, H2Val p ω = 0 := by
    intro ω
    have hMle : MCount ω ≤ 1 := MCount_le ω
    have hcases : MCount ω = 0 ∨ MCount ω = 1 := Nat.le_one_iff_eq_zero_or_eq_one.mp hMle
    unfold H2Val XVal rOfP nuOfNP wOfP
    rcases hcases with h0 | h0 <;> rw [h0] <;> simp <;> ring
  unfold condSqNorm cellSum
  apply Finset.sum_eq_zero; intro i _
  apply Finset.sum_eq_zero; intro j _
  have h0 : ∑ ω ∈ cellSet 1 i j, configWeight 1 p ω * H2Val p ω = 0 :=
    Finset.sum_eq_zero fun ω _ => by rw [hH2_zero ω, mul_zero]
  rw [h0]
  norm_num

/-- Equation `eq:omegaone` & Theorem 6.1 (`n = 1`):
`R_1(t) = B_1(t) = H_0(t) = 4 t / (e^{4t} - 1)` for every `t > 0`. -/
theorem ehrenfest_n1_exact {t : ℝ} (ht : 0 < t) :
    ehrenfestRetained 1 t = Bn 1 t ∧
    Bn 1 t = H0 t ∧
    H0 t = 4 * t / (Real.exp (4 * t) - 1) := by
  have horth := orthogonal_decomposition_Rn (n := 1) (by omega) ht
  dsimp only at horth
  rw [condSqNorm_H2_n1, mul_zero, add_zero] at horth
  have hR1 : ehrenfestRetained 1 t = Bn 1 t := by
    have ht0 : t ≠ 0 := ne_of_gt ht
    simp only [Nat.cast_one, one_mul] at horth
    exact mul_left_cancel₀ ht0 horth
  have hBH : Bn 1 t = H0 t := by
    unfold Bn H0
    have h1 : Real.exp (4 * t) - 1 ≠ 0 := ne_of_gt (exp_four_sub_one_pos ht)
    have h2 : Real.exp (4 * t) + 1 ≠ 0 := by linarith [Real.exp_pos (4 * t)]
    simp only [Nat.cast_one, one_mul]
    have hden : Real.exp (4 * t) - 1 + 2 = Real.exp (4 * t) + 1 := by ring
    rw [hden]
    field_simp
  exact ⟨hR1, hBH, rfl⟩

/-! ### Exact singular-population evaluations (`n = 2` and `n = 3`) -/

/-- `H_2` evaluated as a function of the natural-number flip count `m`. -/
private def h2Poly (n : ℕ) (p : ℝ) (m : ℕ) : ℝ :=
  ((m : ℝ) - (n : ℝ) * p) ^ 2 - rOfP p * ((m : ℝ) - (n : ℝ) * p) - nuOfNP n p

private lemma H2Val_eq_h2Poly (n : ℕ) (p : ℝ) (ω : Config n) :
    H2Val p ω = h2Poly n p (MCount ω) := rfl

/-- Exact evaluation of `𝔼[Ĥ_2^2]` for `n = 2` (Appendix F):
`𝔼[Ĥ_2^2] = 2 w^2 / h`, with strict gap `h d / 2 - 𝔼[Ĥ_2^2] = r^2 / (2 h) > 0`. -/
theorem condSqNorm_H2_n2 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    condSqNorm 2 p (H2Val p) = 2 * wOfP p ^ 2 / hOfP p ∧
    hOfP p * dOfNP 2 p / 2 - condSqNorm 2 p (H2Val p) = rOfP p ^ 2 / (2 * hOfP p) ∧
    condSqNorm 2 p (H2Val p) < hOfP p * dOfNP 2 p / 2 := by
  have hh0 : 0 < 2 * p ^ 2 - 2 * p + 1 := by
    have : 2 * p ^ 2 - 2 * p + 1 = hOfP p := by unfold hOfP wOfP; ring
    rw [this]; exact hOfP_pos
  have hhne : 2 * p ^ 2 - 2 * p + 1 ≠ 0 := ne_of_gt hh0
  have hcell : ∀ i j : ℕ, i ≤ 2 → j ≤ 2 →
      (cellSum 2 p i j (H2Val p)) ^ 2 / cellMass 2 p i j =
      if (i = 0 ∧ j = 0) ∨ (i = 2 ∧ j = 2) then p ^ 4 * (1 - p) ^ 2
      else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then p ^ 2 * (1 - p) ^ 4
      else if i = 1 ∧ j = 1 then 8 * p ^ 4 * (1 - p) ^ 4 / (2 * p ^ 2 - 2 * p + 1)
      else 2 * p ^ 3 * (1 - p) ^ 3 := by
    intro i j hi hj
    have hmass_ne : cellMass 2 p i j ≠ 0 :=
      ne_of_gt (cellMass_pos hi hj hp0 (by linarith))
    rw [div_eq_iff hmass_ne]
    rw [show H2Val p = fun ω => h2Poly 2 p (MCount ω) from rfl,
      cellSum_of_MCount hi hj p (h2Poly 2 p), cellMass_eq_pi_mul_kernel hi hj p]
    interval_cases i <;> interval_cases j <;>
    · simp only [ehrenfestPi, ehrenfestKernel, h2Poly, rOfP, nuOfNP, wOfP,
        Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      norm_num [Nat.choose]
      set D : ℝ := 2 * p ^ 2 - 2 * p + 1
      have hD : D ≠ 0 := hhne
      field_simp
      try rw [show D = 2 * p ^ 2 - 2 * p + 1 from rfl]
      ring
  have hval : condSqNorm 2 p (H2Val p) = 2 * wOfP p ^ 2 / hOfP p := by
    unfold condSqNorm
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [hcell 0 0 (by omega) (by omega), hcell 0 1 (by omega) (by omega),
        hcell 0 2 (by omega) (by omega), hcell 1 0 (by omega) (by omega),
        hcell 1 1 (by omega) (by omega), hcell 1 2 (by omega) (by omega),
        hcell 2 0 (by omega) (by omega), hcell 2 1 (by omega) (by omega),
        hcell 2 2 (by omega) (by omega)]
    norm_num
    unfold hOfP wOfP
    have hden : 1 - 2 * (p * (1 - p)) = 2 * p ^ 2 - 2 * p + 1 := by ring
    rw [hden]
    set D : ℝ := 2 * p ^ 2 - 2 * p + 1
    have hD : D ≠ 0 := hhne
    field_simp
    rw [show D = 2 * p ^ 2 - 2 * p + 1 from rfl]
    ring
  have hgap : hOfP p * dOfNP 2 p / 2 - condSqNorm 2 p (H2Val p) = rOfP p ^ 2 / (2 * hOfP p) := by
    rw [hval]
    have hh_ne : hOfP p ≠ 0 := ne_of_gt hOfP_pos
    unfold hOfP dOfNP nuOfNP rOfP wOfP
    have hden : 1 - 2 * (p * (1 - p)) ≠ 0 := by
      have : 1 - 2 * (p * (1 - p)) = hOfP p := rfl
      rw [this]; exact hh_ne
    field_simp
    ring
  have hgap_pos : 0 < rOfP p ^ 2 / (2 * hOfP p) :=
    div_pos (sq_pos_of_pos (rOfP_pos hp1)) (mul_pos (by norm_num) hOfP_pos)
  exact ⟨hval, hgap, by linarith⟩

/-- Exact evaluation of `𝔼[Ĥ_2^2]` for `n = 3` (Appendix F):
`𝔼[Ĥ_2^2] = 6 w^2 (1 + 2 w)(2 - 7 w) / (2 - 8 w + 9 w^2)`,
with strict gap `(1 + 2 w)^2 (33 w^2 - 16 w + 2) / (2 (2 - 8 w + 9 w^2)) > 0`. -/
theorem condSqNorm_H2_n3 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    condSqNorm 3 p (H2Val p) =
      6 * wOfP p ^ 2 * (1 + 2 * wOfP p) * (2 - 7 * wOfP p) /
        (2 - 8 * wOfP p + 9 * wOfP p ^ 2) ∧
    hOfP p * dOfNP 3 p / 2 - condSqNorm 3 p (H2Val p) =
      (1 + 2 * wOfP p) ^ 2 * (33 * wOfP p ^ 2 - 16 * wOfP p + 2) /
        (2 * (2 - 8 * wOfP p + 9 * wOfP p ^ 2)) ∧
    condSqNorm 3 p (H2Val p) < hOfP p * dOfNP 3 p / 2 := by
  have hq1_pos : 0 < 3 * p ^ 2 - 2 * p + 1 := by nlinarith [sq_nonneg (p - 1 / 3)]
  have hq2_pos : 0 < 3 * p ^ 2 - 4 * p + 2 := by nlinarith [sq_nonneg (p - 2 / 3)]
  have hq1ne : 3 * p ^ 2 - 2 * p + 1 ≠ 0 := ne_of_gt hq1_pos
  have hq2ne : 3 * p ^ 2 - 4 * p + 2 ≠ 0 := ne_of_gt hq2_pos
  have hden_eq : 2 - 8 * wOfP p + 9 * wOfP p ^ 2 =
      (3 * p ^ 2 - 2 * p + 1) * (3 * p ^ 2 - 4 * p + 2) := by
    unfold wOfP; ring
  have hden_pos : 0 < 2 - 8 * wOfP p + 9 * wOfP p ^ 2 := by
    rw [hden_eq]; exact mul_pos hq1_pos hq2_pos
  have hden_ne : 2 - 8 * wOfP p + 9 * wOfP p ^ 2 ≠ 0 := ne_of_gt hden_pos
  have hcell : ∀ i j : ℕ, i ≤ 3 → j ≤ 3 →
      (cellSum 3 p i j (H2Val p)) ^ 2 / cellMass 3 p i j =
      if (i = 0 ∧ j = 0) ∨ (i = 3 ∧ j = 3) then (9 / 2 : ℝ) * p ^ 4 * (1 - p) ^ 3
      else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then (9 / 2 : ℝ) * p ^ 3 * (1 - p) ^ 4
      else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then
        (3 / 2 : ℝ) * p ^ 3 * (1 - p) ^ 2 * (3 * p - 2) ^ 2
      else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then
        (3 / 2 : ℝ) * p ^ 2 * (1 - p) ^ 3 * (3 * p - 1) ^ 2
      else if (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 2) then
        (3 / 2 : ℝ) * p ^ 4 * (1 - p) ^ 3 * (9 * p - 5) ^ 2 / (3 * p ^ 2 - 2 * p + 1)
      else
        (3 / 2 : ℝ) * p ^ 3 * (1 - p) ^ 4 * (9 * p - 4) ^ 2 / (3 * p ^ 2 - 4 * p + 2) := by
    intro i j hi hj
    have hmass_ne : cellMass 3 p i j ≠ 0 :=
      ne_of_gt (cellMass_pos hi hj hp0 (by linarith))
    rw [div_eq_iff hmass_ne]
    rw [show H2Val p = fun ω => h2Poly 3 p (MCount ω) from rfl,
      cellSum_of_MCount hi hj p (h2Poly 3 p), cellMass_eq_pi_mul_kernel hi hj p]
    interval_cases i <;> interval_cases j <;>
    · simp only [ehrenfestPi, ehrenfestKernel, h2Poly, rOfP, nuOfNP, wOfP,
        Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      norm_num [Nat.choose]
      set D1 : ℝ := 3 * p ^ 2 - 2 * p + 1
      set D2 : ℝ := 3 * p ^ 2 - 4 * p + 2
      have hD1 : D1 ≠ 0 := hq1ne
      have hD2 : D2 ≠ 0 := hq2ne
      field_simp
      try rw [show D1 = 3 * p ^ 2 - 2 * p + 1 from rfl]
      try rw [show D2 = 3 * p ^ 2 - 4 * p + 2 from rfl]
      ring
  have hval : condSqNorm 3 p (H2Val p) =
      6 * wOfP p ^ 2 * (1 + 2 * wOfP p) * (2 - 7 * wOfP p) /
        (2 - 8 * wOfP p + 9 * wOfP p ^ 2) := by
    unfold condSqNorm
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [hcell 0 0 (by omega) (by omega), hcell 0 1 (by omega) (by omega),
        hcell 0 2 (by omega) (by omega), hcell 0 3 (by omega) (by omega),
        hcell 1 0 (by omega) (by omega), hcell 1 1 (by omega) (by omega),
        hcell 1 2 (by omega) (by omega), hcell 1 3 (by omega) (by omega),
        hcell 2 0 (by omega) (by omega), hcell 2 1 (by omega) (by omega),
        hcell 2 2 (by omega) (by omega), hcell 2 3 (by omega) (by omega),
        hcell 3 0 (by omega) (by omega), hcell 3 1 (by omega) (by omega),
        hcell 3 2 (by omega) (by omega), hcell 3 3 (by omega) (by omega)]
    norm_num
    rw [hden_eq]
    unfold wOfP
    set D1 : ℝ := 3 * p ^ 2 - 2 * p + 1
    set D2 : ℝ := 3 * p ^ 2 - 4 * p + 2
    have hD1 : D1 ≠ 0 := hq1ne
    have hD2 : D2 ≠ 0 := hq2ne
    field_simp
    rw [show D1 = 3 * p ^ 2 - 2 * p + 1 from rfl, show D2 = 3 * p ^ 2 - 4 * p + 2 from rfl]
    ring
  have hgap : hOfP p * dOfNP 3 p / 2 - condSqNorm 3 p (H2Val p) =
      (1 + 2 * wOfP p) ^ 2 * (33 * wOfP p ^ 2 - 16 * wOfP p + 2) /
        (2 * (2 - 8 * wOfP p + 9 * wOfP p ^ 2)) := by
    rw [hval]
    unfold hOfP dOfNP nuOfNP rOfP
    have hrew : (1 - 2 * wOfP p) * (2 * ((3 : ℕ) : ℝ) * wOfP p + (1 - 2 * p) ^ 2) / 2 -
        6 * wOfP p ^ 2 * (1 + 2 * wOfP p) * (2 - 7 * wOfP p) /
          (2 - 8 * wOfP p + 9 * wOfP p ^ 2) =
        (1 + 2 * wOfP p) ^ 2 * (33 * wOfP p ^ 2 - 16 * wOfP p + 2) /
          (2 * (2 - 8 * wOfP p + 9 * wOfP p ^ 2)) := by
      have hr2 : (1 - 2 * p) ^ 2 = 1 - 4 * wOfP p := by unfold wOfP; ring
      rw [hr2]
      push_cast
      set D : ℝ := 2 - 8 * wOfP p + 9 * wOfP p ^ 2
      have hD : D ≠ 0 := hden_ne
      field_simp
      rw [show D = 2 - 8 * wOfP p + 9 * wOfP p ^ 2 from rfl]
      ring
    simpa [mul_assoc] using hrew
  have hquad_pos : 0 < 33 * wOfP p ^ 2 - 16 * wOfP p + 2 := by
    have : 33 * wOfP p ^ 2 - 16 * wOfP p + 2 =
        33 * (wOfP p - 8 / 33) ^ 2 + 2 / 33 := by ring
    rw [this]
    have := sq_nonneg (wOfP p - 8 / 33)
    linarith
  have h1w_pos : 0 < 1 + 2 * wOfP p := by
    have := wOfP_pos hp0 (by linarith)
    linarith
  have hgap_pos : 0 < (1 + 2 * wOfP p) ^ 2 * (33 * wOfP p ^ 2 - 16 * wOfP p + 2) /
      (2 * (2 - 8 * wOfP p + 9 * wOfP p ^ 2)) := by positivity
  exact ⟨hval, hgap, by linarith⟩

/-- Exact `README.md` / `checks/check_envelope.py` rational table at `p = 1/4`
(`t = (log 2) / 2`):
`R_1(t)/t = 4/3`, `R_2(2t)/t = 14/15`, `R_3(3t)/t = 428/627`. -/
theorem ehrenfest_readme_table_p_quarter :
    let t := Real.log 2 / 2
    ehrenfestRetained 1 t / t = 4 / 3 ∧
    ehrenfestRetained 2 t / t = 14 / 15 ∧
    ehrenfestRetained 3 t / t = 428 / 627 := by
  intro t
  have ht_pos : 0 < t := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have ht0 : t ≠ 0 := ne_of_gt ht_pos
  have hp_eq : pOfTime t = 1 / 4 := by
    unfold pOfTime
    have harg : -2 * t = -Real.log 2 := by dsimp [t]; ring
    rw [harg, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hgt : gammaOfTime t = (8 / 3 : ℝ) * t := by
    unfold gammaOfTime
    rw [hp_eq]
    unfold rOfP wOfP
    ring
  have hBn_val : ∀ n : ℕ, 1 ≤ n →
      Bn n t / t = 64 / 9 * ((3 / 16 : ℝ) * (5 / 8)) / (2 * ((n : ℝ) * (3 / 16)) + 1 / 4) := by
    intro n hn
    have h := Bn_eq_gamma_sq hn ht_pos
    rw [hgt, hp_eq] at h
    unfold hOfP dOfNP nuOfNP rOfP wOfP at h
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hden : 2 * ((n : ℝ) * (1 / 4 * (1 - 1 / 4))) + (1 - 2 * (1 / 4)) ^ 2 ≠ 0 := by
      have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
      nlinarith
    have hden' : 2 * ((n : ℝ) * (3 / 16)) + 1 / 4 ≠ 0 := by
      have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
      nlinarith
    have hrew : (n : ℝ) * t * Bn n t =
        (n : ℝ) * t ^ 2 * (64 / 9 * (3 / 16 * (5 / 8)) / (2 * ((n : ℝ) * (3 / 16)) + 1 / 4)) := by
      rw [h]
      field_simp
      ring
    have hdiv : Bn n t =
        t * (64 / 9 * (3 / 16 * (5 / 8)) / (2 * ((n : ℝ) * (3 / 16)) + 1 / 4)) := by
      have hnt0 : (n : ℝ) * t ≠ 0 := mul_ne_zero hn0 ht0
      apply mul_left_cancel₀ hnt0
      linarith
    rw [hdiv]
    field_simp
  refine ⟨?_, ?_, ?_⟩
  · have h1 := (ehrenfest_n1_exact ht_pos).1
    rw [h1, hBn_val 1 (by omega)]
    norm_num
  · have horth := orthogonal_decomposition_Rn (n := 2) (by omega) ht_pos
    dsimp only at horth
    have h2 := (condSqNorm_H2_n2 (p := pOfTime t) (by rw [hp_eq]; norm_num)
      (by rw [hp_eq]; norm_num)).1
    rw [h2, hgt, hp_eq] at horth
    have hB2 := hBn_val 2 (by omega)
    unfold hOfP dOfNP nuOfNP rOfP wOfP at horth
    have hB2' : Bn 2 t = (5 / 6 : ℝ) * t := by
      have hval : Bn 2 t / t = 5 / 6 := by rw [hB2]; norm_num
      have := congrArg (· * t) hval
      rw [div_mul_cancel_pos ht_pos] at this
      exact this
    rw [hB2'] at horth
    have hR2 : ehrenfestRetained 2 t = (14 / 15 : ℝ) * t := by
      have h2t0 : 2 * t ≠ 0 := by linarith
      apply mul_left_cancel₀ h2t0
      have hnorm : ((2 : ℕ) : ℝ) * t * ehrenfestRetained 2 t = 2 * t * ehrenfestRetained 2 t := by
        norm_num
      rw [← hnorm, horth]
      norm_num
      ring
    rw [hR2]
    field_simp
  · have horth := orthogonal_decomposition_Rn (n := 3) (by omega) ht_pos
    dsimp only at horth
    have h3 := (condSqNorm_H2_n3 (p := pOfTime t) (by rw [hp_eq]; norm_num)
      (by rw [hp_eq]; norm_num)).1
    rw [h3, hgt, hp_eq] at horth
    have hB3 := hBn_val 3 (by omega)
    unfold dOfNP nuOfNP rOfP wOfP at horth
    have hB3' : Bn 3 t = (20 / 33 : ℝ) * t := by
      have hval : Bn 3 t / t = 20 / 33 := by rw [hB3]; norm_num
      have := congrArg (· * t) hval
      rw [div_mul_cancel_pos ht_pos] at this
      exact this
    rw [hB3'] at horth
    have hR3 : ehrenfestRetained 3 t = (428 / 627 : ℝ) * t := by
      have h3t0 : 3 * t ≠ 0 := by linarith
      apply mul_left_cancel₀ h3t0
      have hnorm : ((3 : ℕ) : ℝ) * t * ehrenfestRetained 3 t = 3 * t * ehrenfestRetained 3 t := by
        norm_num
      rw [← hnorm, horth]
      norm_num
      ring
    rw [hR3]
    field_simp

/-! ### Positive rational majorant for `n ≥ 4` (Appendix F, Eqs. `eq:gaussian-Q`–`eq:gaussian-norm-gap`) -/

/-- Denominator polynomial `Q(n, w)` (Eq. `eq:gaussian-Q`). -/
def QPoly (n : ℕ) (w : ℝ) : ℝ :=
  12 * (n : ℝ) ^ 3 * w ^ 3 - 142 * (n : ℝ) ^ 2 * w ^ 3 + 23 * (n : ℝ) ^ 2 * w ^ 2 +
    624 * (n : ℝ) * w ^ 3 - 240 * (n : ℝ) * w ^ 2 + 24 * (n : ℝ) * w -
    1152 * w ^ 3 + 784 * w ^ 2 - 180 * w + 14

/-- Gap numerator polynomial `P(n, w)` (Eq. `eq:gaussian-P`). -/
def PPoly (n : ℕ) (w : ℝ) : ℝ :=
  -3 * w ^ 2 * (1 - 2 * w) * (n : ℝ) ^ 2 +
    w * (76 * w ^ 2 - 28 * w + 4) * (n : ℝ) +
    576 * w ^ 3 - 536 * w ^ 2 + 152 * w - 14

/-- Rational upper certificate `C_n(p) = κ (1 - vᵀ G⁻¹ v)` (Eq. `eq:gaussian-norm-certificate`). -/
def CnMajorant (n : ℕ) (p : ℝ) : ℝ :=
  (n : ℝ) * ((n : ℝ) - 1) * wOfP p ^ 2 * dOfNP n p *
    (3 * (n : ℝ) * wOfP p * hOfP p + 200 * wOfP p ^ 2 - 110 * wOfP p + 14) /
    QPoly n (wOfP p)

/-- Positivity of `Q(n, w)` for all `n ≥ 4` and `0 < w < 1/4` (Appendix F). -/
lemma QPoly_pos {n : ℕ} (hn : 4 ≤ n) {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1 / 4) :
    0 < QPoly n w := by
  set k : ℝ := (n : ℝ) - 4
  set v : ℝ := 1 / 4 - w
  have hk : 0 ≤ k := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp [k]; linarith
  have hv : 0 < v := by dsimp [v]; linarith
  have hid : QPoly n w =
      12 * w ^ 3 * k ^ 3 + (2 * w ^ 3 + 23 * w ^ 2) * k ^ 2 +
        w * (64 * v ^ 2 + 24 * v + 14) * k +
        160 * v ^ 3 + 72 * v ^ 2 + 18 * v + 5 / 2 := by
    unfold QPoly
    dsimp [k, v]
    ring
  rw [hid]
  have h1 : 0 ≤ 12 * w ^ 3 * k ^ 3 := by positivity
  have h2 : 0 ≤ (2 * w ^ 3 + 23 * w ^ 2) * k ^ 2 := by positivity
  have h3 : 0 ≤ w * (64 * v ^ 2 + 24 * v + 14) * k := by positivity
  have h4 : 0 < 160 * v ^ 3 + 72 * v ^ 2 + 18 * v + 5 / 2 := by positivity
  linarith

/-- Strict negativity of `P(n, w)` for all `n ≥ 4` and `0 < w < 1/4` (Appendix F). -/
lemma PPoly_neg {n : ℕ} (hn : 4 ≤ n) {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1 / 4) :
    PPoly n w < 0 := by
  by_cases hw316 : w ≤ 3 / 16
  · -- Regime 1: 0 < w ≤ 3/16 via negative discriminant -8 w^2 Z(w)
    set u : ℝ := 3 / 16 - w
    have hu : 0 ≤ u := by dsimp [u]; linarith
    set Z : ℝ := 1006 * w ^ 4 - 1940 * w ^ 3 + 1086 * w ^ 2 - 242 * w + 19
    have hZ_eq : Z =
        1006 * u ^ 4 + (2371 / 2 : ℝ) * u ^ 3 + (13245 / 64 : ℝ) * u ^ 2 +
          (6571 / 512 : ℝ) * u + (8519 / 32768 : ℝ) := by
      dsimp [Z, u]; ring
    have hZ_pos : 0 < Z := by rw [hZ_eq]; positivity
    have hcomp : (-12 * w ^ 2 * (1 - 2 * w)) * PPoly n w =
        (6 * w ^ 2 * (1 - 2 * w) * (n : ℝ) - w * (76 * w ^ 2 - 28 * w + 4)) ^ 2 +
          8 * w ^ 2 * Z := by
      unfold PPoly
      dsimp [Z]
      ring
    have hrhs_pos : 0 <
        (6 * w ^ 2 * (1 - 2 * w) * (n : ℝ) - w * (76 * w ^ 2 - 28 * w + 4)) ^ 2 +
          8 * w ^ 2 * Z := by
      have hsq := sq_nonneg (6 * w ^ 2 * (1 - 2 * w) * (n : ℝ) - w * (76 * w ^ 2 - 28 * w + 4))
      have h8 : 0 < 8 * w ^ 2 * Z := by positivity
      linarith
    have hlead_pos : 0 < 12 * w ^ 2 * (1 - 2 * w) := by
      have h12w : 0 < 1 - 2 * w := by linarith
      positivity
    nlinarith
  · -- Regime 2: 3/16 < w < 1/4 via concavity at n = 4
    set k : ℝ := (n : ℝ) - 4
    set v : ℝ := 1 / 4 - w
    have hk : 0 ≤ k := by
      have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      dsimp [k]; linarith
    have hv_pos : 0 < v := by dsimp [v]; linarith
    have hv_le : v ≤ 1 / 16 := by dsimp [v]; linarith
    have hdecomp : PPoly n w =
        (-976 * v ^ 3 + 36 * v ^ 2 - 3 * v - 1 / 4) +
        (w * (124 * v ^ 2 - 10 * v - 5 / 4)) * k -
        3 * w ^ 2 * (1 - 2 * w) * k ^ 2 := by
      unfold PPoly
      dsimp [k, v]
      ring
    have hP4 : -976 * v ^ 3 + 36 * v ^ 2 - 3 * v - 1 / 4 < 0 := by
      have hv2 : 36 * v ^ 2 ≤ (9 / 4 : ℝ) * v := by nlinarith
      have hv3 : 0 ≤ 976 * v ^ 3 := by positivity
      linarith
    have hdP4 : 124 * v ^ 2 - 10 * v - 5 / 4 < 0 := by
      have hv2 : 124 * v ^ 2 ≤ (31 / 4 : ℝ) * v := by nlinarith
      linarith
    have hterm2 : w * (124 * v ^ 2 - 10 * v - 5 / 4) * k ≤ 0 := by
      have hw_neg : w * (124 * v ^ 2 - 10 * v - 5 / 4) ≤ 0 := by nlinarith
      nlinarith
    have hterm3 : 0 ≤ 3 * w ^ 2 * (1 - 2 * w) * k ^ 2 := by
      have h12w : 0 < 1 - 2 * w := by linarith
      positivity
    linarith

/-- Explicit 3-control upper bound `𝔼[Ĥ_2^2] ≤ C_n(p)` for all `n ≥ 4` and `0 < p < 1/2`
(Appendix F, Eq. `eq:gaussian-norm-certificate`). -/
theorem condSqNorm_H2_le_Cn {n : ℕ} (hn : 4 ≤ n) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    condSqNorm n p (H2Val p) ≤ CnMajorant n p := by
  have hw_pos : 0 < wOfP p := wOfP_pos hp0 (by linarith)
  have hw_lt : wOfP p < 1 / 4 := wOfP_lt_quarter hp1
  have hQ_pos : 0 < QPoly n (wOfP p) := QPoly_pos hn hw_pos hw_lt
  have hQ0 : QPoly n (wOfP p) ≠ 0 := ne_of_gt hQ_pos
  -- Explicit optimal control vector c = G⁻¹ v
  let c0 : ℝ := rOfP p *
    (12 * wOfP p ^ 2 * (n : ℝ) ^ 2 - 142 * wOfP p ^ 2 * (n : ℝ) + 48 * wOfP p ^ 2 +
      23 * wOfP p * (n : ℝ) + 8 * wOfP p - 4) / (2 * QPoly n (wOfP p))
  let c1 : ℝ := -dOfNP n p * (6 * wOfP p * (n : ℝ) - 68 * wOfP p + 13) / (2 * QPoly n (wOfP p))
  let c2 : ℝ := 3 * rOfP p * dOfNP n p / (2 * QPoly n (wOfP p))
  -- Cell sums of H_2 - c_0 T_0 - c_1 T_1 - c_2 T_2 agree identically with cell sums of H_2
  let R_ctrl : Config n → ℝ := fun ω =>
    H2Val p ω - c0 * T0Val p ω - c1 * T1Val p ω - c2 * T2Val p ω
  have hcell_eq : ∀ i j : ℕ, cellSum n p i j R_ctrl = cellSum n p i j (H2Val p) := by
    intro i j
    have h0 : cellSum n p i j (T0Val p) = 0 := posterior_recurrence n p i j (fun _ => 1)
    have h1 : cellSum n p i j (T1Val p) = 0 :=
      posterior_recurrence n p i j (fun m => (m - (n : ℝ) * p) - 1)
    have h2 : cellSum n p i j (T2Val p) = 0 :=
      posterior_recurrence n p i j (fun m =>
        ((m - (n : ℝ) * p) ^ 2 - rOfP p * (m - (n : ℝ) * p) - nuOfNP n p) -
          2 * (m - (n : ℝ) * p) + 2 + rOfP p)
    have hlin : cellSum n p i j R_ctrl =
        cellSum n p i j (H2Val p) - c0 * cellSum n p i j (T0Val p) -
          c1 * cellSum n p i j (T1Val p) - c2 * cellSum n p i j (T2Val p) := by
      unfold cellSum R_ctrl
      have hterm : ∀ ω ∈ cellSet n i j,
          configWeight n p ω * (H2Val p ω - c0 * T0Val p ω - c1 * T1Val p ω - c2 * T2Val p ω) =
            configWeight n p ω * H2Val p ω - c0 * (configWeight n p ω * T0Val p ω) -
            c1 * (configWeight n p ω * T1Val p ω) - c2 * (configWeight n p ω * T2Val p ω) := by
        intro ω _; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hlin, h0, h1, h2]
    ring
  have hcond_eq : condSqNorm n p (H2Val p) = condSqNorm n p R_ctrl := by
    unfold condSqNorm
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [hcell_eq i j]
  -- Apply conditional Jensen to R_ctrl
  have hjensen : condSqNorm n p R_ctrl ≤ configExp n p (fun ω => R_ctrl ω ^ 2) :=
    condSqNorm_le_configExp_sq n hp0 (by linarith) R_ctrl
  -- Expand E[R_ctrl^2] using the exact Gram matrix entries
  have hexp_R : configExp n p (fun ω => R_ctrl ω ^ 2) =
      kappaNP n p *
        (1 - 2 * c0 * gramV0 p - 2 * c1 * gramV1 n p - 2 * c2 * gramV2 n p +
          c0 ^ 2 * gramG00 n p + c1 ^ 2 * gramG11 n p + c2 ^ 2 * gramG22 n p +
          2 * c0 * c1 * gramG01 n p + 2 * c0 * c2 * gramG02 n p + 2 * c1 * c2 * gramG12 n p) := by
    have hsq_exp : ∀ ω : Config n, R_ctrl ω ^ 2 =
        H2Val p ω ^ 2 +
        (-2 * c0) * (H2Val p ω * T0Val p ω) +
        (-2 * c1) * (H2Val p ω * T1Val p ω) +
        (-2 * c2) * (H2Val p ω * T2Val p ω) +
        c0 ^ 2 * (T0Val p ω * T0Val p ω) +
        c1 ^ 2 * (T1Val p ω * T1Val p ω) +
        c2 ^ 2 * (T2Val p ω * T2Val p ω) +
        (2 * c0 * c1) * (T0Val p ω * T1Val p ω) +
        (2 * c0 * c2) * (T0Val p ω * T2Val p ω) +
        (2 * c1 * c2) * (T1Val p ω * T2Val p ω) := by
      intro ω; dsimp [R_ctrl]; ring
    have hce_add : ∀ F G : Config n → ℝ,
        configExp n p (fun ω => F ω + G ω) = configExp n p F + configExp n p G := by
      intro F G; unfold configExp
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro ω _; ring
    have hce_mul : ∀ (a : ℝ) (F : Config n → ℝ),
        configExp n p (fun ω => a * F ω) = a * configExp n p F := by
      intro a F; unfold configExp
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro ω _; ring
    have hce_congr : ∀ {F G : Config n → ℝ}, (∀ ω, F ω = G ω) →
        configExp n p F = configExp n p G := fun h => by
      unfold configExp; exact Finset.sum_congr rfl (fun ω _ => by rw [h ω])
    rw [hce_congr hsq_exp]
    simp only [hce_add, hce_mul, exp_H2_sq, exp_H2_mul_T0, exp_H2_mul_T1, exp_H2_mul_T2,
      exp_T0_sq, exp_T0_T1, exp_T0_T2, exp_T1_sq, exp_T1_T2, exp_T2_sq]
    unfold kappaNP
    ring
  -- Verify G * c = v so the quadratic form collapses to κ (1 - vᵀ c) = CnMajorant n p
  have hGc0 : gramG00 n p * c0 + gramG01 n p * c1 + gramG02 n p * c2 = gramV0 p := by
    dsimp [c0, c1, c2, gramG00, gramG01, gramG02, gramV0, dOfNP, nuOfNP]
    field_simp
    unfold QPoly rOfP wOfP
    ring
  have hGc1 : gramG01 n p * c0 + gramG11 n p * c1 + gramG12 n p * c2 = gramV1 n p := by
    dsimp [c0, c1, c2, gramG01, gramG11, gramG12, gramV1, dOfNP, nuOfNP]
    field_simp
    unfold QPoly rOfP wOfP
    ring
  have hGc2 : gramG02 n p * c0 + gramG12 n p * c1 + gramG22 n p * c2 = gramV2 n p := by
    dsimp [c0, c1, c2, gramG02, gramG12, gramG22, gramV2, dOfNP, nuOfNP]
    field_simp
    unfold QPoly rOfP wOfP
    ring
  have hquad_collapse :
      1 - 2 * c0 * gramV0 p - 2 * c1 * gramV1 n p - 2 * c2 * gramV2 n p +
        c0 ^ 2 * gramG00 n p + c1 ^ 2 * gramG11 n p + c2 ^ 2 * gramG22 n p +
        2 * c0 * c1 * gramG01 n p + 2 * c0 * c2 * gramG02 n p + 2 * c1 * c2 * gramG12 n p =
      1 - c0 * gramV0 p - c1 * gramV1 n p - c2 * gramV2 n p := by
    have hcomb :
        1 - 2 * c0 * gramV0 p - 2 * c1 * gramV1 n p - 2 * c2 * gramV2 n p +
          c0 ^ 2 * gramG00 n p + c1 ^ 2 * gramG11 n p + c2 ^ 2 * gramG22 n p +
          2 * c0 * c1 * gramG01 n p + 2 * c0 * c2 * gramG02 n p + 2 * c1 * c2 * gramG12 n p =
        (1 - 2 * c0 * gramV0 p - 2 * c1 * gramV1 n p - 2 * c2 * gramV2 n p) +
          c0 * (gramG00 n p * c0 + gramG01 n p * c1 + gramG02 n p * c2) +
          c1 * (gramG01 n p * c0 + gramG11 n p * c1 + gramG12 n p * c2) +
          c2 * (gramG02 n p * c0 + gramG12 n p * c1 + gramG22 n p * c2) := by ring
    rw [hcomb, hGc0, hGc1, hGc2]
    ring
  have hCn_eq : kappaNP n p * (1 - c0 * gramV0 p - c1 * gramV1 n p - c2 * gramV2 n p) =
      CnMajorant n p := by
    dsimp [c0, c1, c2, gramV0, gramV1, gramV2, CnMajorant, kappaNP, dOfNP, nuOfNP, hOfP]
    field_simp
    unfold QPoly rOfP wOfP
    ring
  rw [hcond_eq]
  calc condSqNorm n p R_ctrl
      ≤ configExp n p (fun ω => R_ctrl ω ^ 2) := hjensen
    _ = CnMajorant n p := by rw [hexp_R, hquad_collapse, hCn_eq]

/-- Exact gap identity `h d / 2 - C_n(p) = -d^2 P(n, w) / (2 Q(n, w))`
(Appendix F, Eq. `eq:gaussian-norm-gap`). -/
theorem gaussian_norm_gap {n : ℕ} (hn : 4 ≤ n) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    hOfP p * dOfNP n p / 2 - CnMajorant n p =
      -(dOfNP n p ^ 2 * PPoly n (wOfP p)) / (2 * QPoly n (wOfP p)) := by
  have hQ0 : QPoly n (wOfP p) ≠ 0 :=
    ne_of_gt (QPoly_pos hn (wOfP_pos hp0 (by linarith)) (wOfP_lt_quarter hp1))
  unfold CnMajorant
  field_simp
  unfold QPoly PPoly hOfP dOfNP nuOfNP rOfP wOfP
  ring

/-- Unified strict bound `𝔼[Ĥ_2^2] < h d / 2` for EVERY integer `n ≥ 1` and EVERY `0 < p < 1/2`. -/
theorem condSqNorm_H2_lt_half_hd {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    condSqNorm n p (H2Val p) < hOfP p * dOfNP n p / 2 := by
  by_cases hn4 : 4 ≤ n
  · have hle := condSqNorm_H2_le_Cn hn4 hp0 hp1
    have hgap := gaussian_norm_gap hn4 hp0 hp1
    have hw_pos := wOfP_pos hp0 (by linarith)
    have hw_lt := wOfP_lt_quarter hp1
    have hQ := QPoly_pos hn4 hw_pos hw_lt
    have hP := PPoly_neg hn4 hw_pos hw_lt
    have hd := dOfNP_pos hn hp0 hp1
    have hpos : 0 < -(dOfNP n p ^ 2 * PPoly n (wOfP p)) / (2 * QPoly n (wOfP p)) := by
      have hnum : 0 < -(dOfNP n p ^ 2 * PPoly n (wOfP p)) := by nlinarith [sq_pos_of_pos hd]
      exact div_pos hnum (by linarith)
    linarith
  · have hcases : n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases hcases with rfl | rfl | rfl
    · rw [condSqNorm_H2_n1]
      exact div_pos (mul_pos hOfP_pos (dOfNP_pos (by omega) hp0 hp1)) (by norm_num)
    · exact (condSqNorm_H2_n2 hp0 hp1).2.2
    · exact (condSqNorm_H2_n3 hp0 hp1).2.2

/-! ### Theorem 6.2 (`thm:finite-gaussian`): The finite Gaussian information envelope -/

/-- Theorem 6.2 (`thm:finite-gaussian`, Eq. `eq:finite-gaussian-envelope`):
for every integer `n ≥ 1` and every `t > 0` (`λ = n t`),
`B_n(t) ≤ R_n(λ) < g(t) / λ`. -/
theorem finite_gaussian_envelope {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    Bn n t ≤ ehrenfestRetained n t ∧ ehrenfestRetained n t < gBench t / ((n : ℝ) * t) := by
  refine ⟨(finite_certificate_endpoint_bounds hn ht).1, ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnt_pos : 0 < (n : ℝ) * t := mul_pos hn_pos ht
  have hp0 := pOfTime_pos ht
  have hp1 : pOfTime t < 1 / 2 := pOfTime_lt_half
  have horth := orthogonal_decomposition_Rn hn ht
  have hlt := condSqNorm_H2_lt_half_hd hn hp0 hp1
  have hcoeff_pos : 0 < gammaOfTime t ^ 2 * rOfP (pOfTime t) ^ 2 / dOfNP n (pOfTime t) ^ 2 := by
    have h1 := gammaOfTime_pos ht
    have h2 := rOfP_pos hp1
    have h3 := dOfNP_pos hn hp0 hp1
    positivity
  have hstrict : (n : ℝ) * t * ehrenfestRetained n t < gBench t := by
    have hsum_eq : (n : ℝ) * t * Bn n t +
        (gammaOfTime t ^ 2 * rOfP (pOfTime t) ^ 2 / dOfNP n (pOfTime t) ^ 2) *
          (hOfP (pOfTime t) * dOfNP n (pOfTime t) / 2) = gBench t := by
      rw [Bn_eq_gamma_sq hn ht, gBench_eq_half_gamma_sq_h ht]
      have hd0 : dOfNP n (pOfTime t) ≠ 0 := ne_of_gt (dOfNP_pos hn hp0 hp1)
      field_simp
      unfold dOfNP
      ring
    have hmul_lt := mul_lt_mul_of_pos_left hlt hcoeff_pos
    linarith
  apply lt_div_of_mul_lt_pos hnt_pos
  linarith

/-- Explicit strict rational correction for `n ≥ 4` (Appendix F):
`λ R_n(λ) ≤ g(t) + γ^2 r^2 P(n, w) / (2 Q(n, w)) < g(t)`. -/
theorem finite_gaussian_strict_correction {n : ℕ} (hn : 4 ≤ n) {t : ℝ} (ht : 0 < t) :
    let p := pOfTime t
    (n : ℝ) * t * ehrenfestRetained n t ≤
      gBench t + gammaOfTime t ^ 2 * rOfP p ^ 2 * PPoly n (wOfP p) / (2 * QPoly n (wOfP p)) ∧
    gBench t + gammaOfTime t ^ 2 * rOfP p ^ 2 * PPoly n (wOfP p) / (2 * QPoly n (wOfP p)) <
      gBench t := by
  intro p
  have hn1 : 1 ≤ n := by omega
  have hp0 := pOfTime_pos ht
  have hp1 : p < 1 / 2 := pOfTime_lt_half
  have hw_pos := wOfP_pos hp0 (by linarith)
  have hw_lt := wOfP_lt_quarter hp1
  have hQ := QPoly_pos hn hw_pos hw_lt
  have hP := PPoly_neg hn hw_pos hw_lt
  have hd := dOfNP_pos hn1 hp0 hp1
  have hd0 : dOfNP n p ≠ 0 := ne_of_gt hd
  have hQ0 : QPoly n (wOfP p) ≠ 0 := ne_of_gt hQ
  have horth := orthogonal_decomposition_Rn hn1 ht
  have hle := condSqNorm_H2_le_Cn hn hp0 hp1
  have hgap := gaussian_norm_gap hn hp0 hp1
  have hCn_eq : CnMajorant n p =
      hOfP p * dOfNP n p / 2 + dOfNP n p ^ 2 * PPoly n (wOfP p) / (2 * QPoly n (wOfP p)) := by
    rw [neg_div] at hgap
    dsimp only [p]
    linarith
  have hcoeff_nn : 0 ≤ gammaOfTime t ^ 2 * rOfP p ^ 2 / dOfNP n p ^ 2 := by positivity
  have hident : (n : ℝ) * t * Bn n t +
      (gammaOfTime t ^ 2 * rOfP p ^ 2 / dOfNP n p ^ 2) * CnMajorant n p =
      gBench t + gammaOfTime t ^ 2 * rOfP p ^ 2 * PPoly n (wOfP p) / (2 * QPoly n (wOfP p)) := by
    rw [hCn_eq, Bn_eq_gamma_sq hn1 ht, gBench_eq_half_gamma_sq_h ht]
    dsimp only [p] at hd0 hQ0 ⊢
    field_simp
    unfold dOfNP
    ring
  constructor
  · have hmul := mul_le_mul_of_nonneg_left hle hcoeff_nn
    linarith
  · have hneg : gammaOfTime t ^ 2 * rOfP p ^ 2 * PPoly n (wOfP p) / (2 * QPoly n (wOfP p)) < 0 := by
      have hpos1 : 0 < gammaOfTime t ^ 2 * rOfP p ^ 2 :=
        mul_pos (sq_pos_of_pos (gammaOfTime_pos ht)) (sq_pos_of_pos (rOfP_pos hp1))
      have hnum : gammaOfTime t ^ 2 * rOfP p ^ 2 * PPoly n (wOfP p) < 0 := by nlinarith
      apply div_lt_of_lt_mul_pos (by linarith : 0 < 2 * QPoly n (wOfP p))
      linarith
    linarith

/-- Theorem 6.2 (`thm:finite-gaussian`, Eq. `eq:finite-gaussian-relative`):
for every `n ≥ 1` and `t > 0` (`λ = n t`),
`1 ≤ R_n(λ) / B_n(t) < 1 + 2 / (n (e^{4t} - 1)) ≤ 1 + 1 / (2 λ)`. -/
theorem finite_gaussian_relative_width {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    1 ≤ ehrenfestRetained n t / Bn n t ∧
    ehrenfestRetained n t / Bn n t < 1 + 2 / ((n : ℝ) * (Real.exp (4 * t) - 1)) ∧
    1 + 2 / ((n : ℝ) * (Real.exp (4 * t) - 1)) ≤ 1 + 1 / (2 * ((n : ℝ) * t)) := by
  have henv := finite_gaussian_envelope hn ht
  have hBpos : 0 < Bn n t := Bn_pos hn ht
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnt_pos : 0 < (n : ℝ) * t := mul_pos hn_pos ht
  have hexp_pos : 0 < Real.exp (4 * t) - 1 := exp_four_sub_one_pos ht
  set x : ℝ := (n : ℝ) * (Real.exp (4 * t) - 1)
  have hx_pos : 0 < x := mul_pos hn_pos hexp_pos
  have hx_ge : 4 * ((n : ℝ) * t) ≤ x := by
    have h4 := four_mul_le_exp_four_sub_one t
    dsimp [x]; nlinarith
  have hratio : gBench t / ((n : ℝ) * t) / Bn n t = 1 + 2 / x := by
    have hBn_g := Bn_eq_gBench_mul_ratio hn ht
    have hg0 : gBench t ≠ 0 := ne_of_gt (gBench_pos ht)
    have hB0 : Bn n t ≠ 0 := ne_of_gt hBpos
    have hnt0 : (n : ℝ) * t ≠ 0 := ne_of_gt hnt_pos
    have hx0 : x ≠ 0 := ne_of_gt hx_pos
    have hx20 : x + 2 ≠ 0 := by linarith
    have hBn_g' : (n : ℝ) * t * Bn n t = gBench t * x / (x + 2) := hBn_g
    have hmul : (gBench t / ((n : ℝ) * t) / Bn n t) * ((n : ℝ) * t * Bn n t) = gBench t := by
      field_simp
    have hmul2 : (1 + 2 / x) * (gBench t * x / (x + 2)) = gBench t := by
      field_simp
    have hntB0 : (n : ℝ) * t * Bn n t ≠ 0 := mul_ne_zero hnt0 hB0
    apply mul_right_cancel₀ hntB0
    rw [hmul, hBn_g', hmul2]
  refine ⟨?_, ?_, ?_⟩
  · apply le_div_of_mul_le_pos hBpos
    linarith [henv.1]
  · rw [← hratio]
    exact div_lt_div_of_mul_lt_pos hBpos hBpos (by nlinarith [henv.2])
  · have h2le : 2 / x ≤ 1 / (2 * ((n : ℝ) * t)) :=
      div_le_div_of_mul_le_pos hx_pos (by linarith) (by linarith)
    linarith

/-- Ten-percent relative width corollary (Section 6.2):
for every `n ≥ 1` and `t > 0` with `λ = n t ≥ 5`, `R_n(λ) / B_n(t) < 11 / 10`. -/
theorem finite_gaussian_ten_percent {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t)
    (hlam : 5 ≤ (n : ℝ) * t) :
    ehrenfestRetained n t / Bn n t < 11 / 10 := by
  have hrel := finite_gaussian_relative_width hn ht
  have hnt_pos : 0 < (n : ℝ) * t := by linarith
  have hbound : 1 / (2 * ((n : ℝ) * t)) ≤ 1 / 10 :=
    div_le_div_of_mul_le_pos (by linarith) (by norm_num) (by linarith)
  linarith

/-- Theorem 6.2 (`thm:finite-gaussian`, Eq. `eq:finite-gaussian-limit`):
for every fixed `t > 0`, the finite Gaussian envelope is asymptotically sharp:
`n t R_n(n t) → g(t)` as `n → ∞`. -/
theorem finite_gaussian_asymptotic_sharpness {t : ℝ} (ht : 0 < t) :
    Filter.Tendsto (fun n : ℕ => (n : ℝ) * t * ehrenfestRetained n t)
      Filter.atTop (nhds (gBench t)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hg_pos : 0 < gBench t := gBench_pos ht
  have hc_pos : 0 < Real.exp (4 * t) - 1 := exp_four_sub_one_pos ht
  obtain ⟨N0, hN0⟩ := exists_nat_gt (2 * gBench t / ((Real.exp (4 * t) - 1) * ε))
  refine ⟨max N0 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right N0 1) hn
  have hnN0 : (N0 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_trans (le_max_left N0 1) hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnt_pos : 0 < (n : ℝ) * t := mul_pos hn_pos ht
  have henv := finite_gaussian_envelope hn1 ht
  have hBn := Bn_eq_gBench_mul_ratio hn1 ht
  set x : ℝ := (n : ℝ) * (Real.exp (4 * t) - 1)
  have hx_pos : 0 < x := mul_pos hn_pos hc_pos
  have hx2_pos : 0 < x + 2 := by linarith
  have hlow : gBench t * x / (x + 2) ≤ (n : ℝ) * t * ehrenfestRetained n t := by
    rw [← hBn]
    exact mul_le_mul_of_nonneg_left henv.1 (le_of_lt hnt_pos)
  have hup : (n : ℝ) * t * ehrenfestRetained n t < gBench t := by
    have hmul := mul_lt_mul_of_pos_left henv.2 hnt_pos
    have hcancel : (n : ℝ) * t * (gBench t / ((n : ℝ) * t)) = gBench t := by
      have h0 : (n : ℝ) * t ≠ 0 := ne_of_gt hnt_pos
      field_simp
    linarith
  have hgap_eq : gBench t - gBench t * x / (x + 2) = 2 * gBench t / (x + 2) := by
    have h0 : x + 2 ≠ 0 := ne_of_gt hx2_pos
    field_simp
    ring
  have hgap_lt : 2 * gBench t / (x + 2) < ε := by
    apply div_lt_of_lt_mul_pos hx2_pos
    have hmul_c : 2 * gBench t < (N0 : ℝ) * ((Real.exp (4 * t) - 1) * ε) := by
      have h1 := mul_lt_mul_of_pos_right hN0 (mul_pos hc_pos hε)
      rw [div_mul_cancel_pos (mul_pos hc_pos hε)] at h1
      exact h1
    have hmul_n : (N0 : ℝ) * ((Real.exp (4 * t) - 1) * ε) ≤ x * ε := by
      dsimp [x]
      have h1 : (N0 : ℝ) * (Real.exp (4 * t) - 1) ≤ (n : ℝ) * (Real.exp (4 * t) - 1) :=
        mul_le_mul_of_nonneg_right hnN0 (le_of_lt hc_pos)
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hε)
      linarith
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end SampledClock

end
