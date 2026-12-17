import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Foundational Arithmetic, Variance, and Exponential Helpers

Version-stable helper lemmas for division inequalities, unnormalized finite
conditional variances (pairwise variance identity, risk minimization, subset
monotonicity, conditional Jensen), and elementary `Real.exp` / `Real.sinh` /
`Real.log` estimates used across the `SampledClock` library.

Author: Samuil Petkov.
-/

noncomputable section

namespace SampledClock


/-! ### Division helpers -/

lemma div_mul_cancel_pos {a b : ℝ} (hb : 0 < b) : a / b * b = a := by
  have hb0 : b ≠ 0 := ne_of_gt hb
  field_simp

lemma mul_div_cancel_pos {a b : ℝ} (hb : 0 < b) : a * b / b = a := by
  have hb0 : b ≠ 0 := ne_of_gt hb
  field_simp

lemma div_le_of_le_mul_pos {a b c : ℝ} (hb : 0 < b) (h : a ≤ c * b) : a / b ≤ c := by
  by_contra hlt
  have h1 : c < a / b := lt_of_not_ge hlt
  have h2 : c * b < a / b * b := mul_lt_mul_of_pos_right h1 hb
  rw [div_mul_cancel_pos hb] at h2
  linarith

lemma div_lt_of_lt_mul_pos {a b c : ℝ} (hb : 0 < b) (h : a < c * b) : a / b < c := by
  by_contra hge
  have h1 : c ≤ a / b := le_of_not_gt hge
  have h2 : c * b ≤ a / b * b := mul_le_mul_of_nonneg_right h1 (le_of_lt hb)
  rw [div_mul_cancel_pos hb] at h2
  linarith

lemma le_div_of_mul_le_pos {a b c : ℝ} (hb : 0 < b) (h : a * b ≤ c) : a ≤ c / b := by
  by_contra hlt
  have h1 : c / b < a := lt_of_not_ge hlt
  have h2 : c / b * b < a * b := mul_lt_mul_of_pos_right h1 hb
  rw [div_mul_cancel_pos hb] at h2
  linarith

lemma lt_div_of_mul_lt_pos {a b c : ℝ} (hb : 0 < b) (h : a * b < c) : a < c / b := by
  by_contra hge
  have h1 : c / b ≤ a := le_of_not_gt hge
  have h2 : c / b * b ≤ a * b := mul_le_mul_of_nonneg_right h1 (le_of_lt hb)
  rw [div_mul_cancel_pos hb] at h2
  linarith

lemma div_le_div_of_mul_le_pos {a b c d : ℝ} (hb : 0 < b) (hd : 0 < d)
    (h : a * d ≤ c * b) : a / b ≤ c / d := by
  apply div_le_of_le_mul_pos hb
  have h1 : a ≤ c * b / d := le_div_of_mul_le_pos hd h
  have h2 : c * b / d = c / d * b := by ring
  linarith

lemma div_lt_div_of_mul_lt_pos {a b c d : ℝ} (hb : 0 < b) (hd : 0 < d)
    (h : a * d < c * b) : a / b < c / d := by
  apply div_lt_of_lt_mul_pos hb
  have h1 : a < c * b / d := lt_div_of_mul_lt_pos hd h
  have h2 : c * b / d = c / d * b := by ring
  linarith

lemma div_eq_div_of_mul_eq_pos {a b c d : ℝ} (hb : 0 < b) (hd : 0 < d)
    (h : a * d = c * b) : a / b = c / d := by
  have hb0 : b ≠ 0 := ne_of_gt hb
  have hd0 : d ≠ 0 := ne_of_gt hd
  field_simp
  rw [mul_comm b c]
  exact h

/-! ### Unnormalized finite conditional variance and risk minimization -/

/-- Unnormalized conditional variance of `k` under weights `w` on a finite set `s`:
`∑ w_i k_i^2 - (∑ w_i k_i)^2 / (∑ w_i)`. -/
def unnormVar {ι : Type*} (s : Finset ι) (w k : ι → ℝ) : ℝ :=
  (∑ i ∈ s, w i * k i ^ 2) - (∑ i ∈ s, w i * k i) ^ 2 / (∑ i ∈ s, w i)

/-- Pairwise variance identity (Appendix A, Eq. `eq:pairwise`):
`∑ w_i k_i^2 - (∑ w_i k_i)^2 / (∑ w_i) = (∑_{i,j} w_i w_j (k_i - k_j)^2) / (2 ∑ w_i)`. -/
lemma pairwise_variance_eq {ι : Type*} (s : Finset ι) (w k : ι → ℝ)
    (hW : 0 < ∑ i ∈ s, w i) :
    unnormVar s w k =
      (∑ i ∈ s, ∑ j ∈ s, w i * w j * (k i - k j) ^ 2) / (2 * ∑ i ∈ s, w i) := by
  set W := ∑ i ∈ s, w i
  set M1 := ∑ i ∈ s, w i * k i
  set M2 := ∑ i ∈ s, w i * k i ^ 2
  have hW0 : W ≠ 0 := ne_of_gt hW
  have hdouble :
      ∑ i ∈ s, ∑ j ∈ s, w i * w j * (k i - k j) ^ 2 = 2 * W * M2 - 2 * M1 ^ 2 := by
    have h1 : ∀ i ∈ s,
        ∑ j ∈ s, w i * w j * (k i - k j) ^ 2 =
          (w i * k i ^ 2) * W - 2 * (w i * k i) * M1 + w i * M2 := by
      intro i _
      have hexp : ∀ j ∈ s,
          w i * w j * (k i - k j) ^ 2 =
            (w i * k i ^ 2) * w j - 2 * (w i * k i) * (w j * k j) + w i * (w j * k j ^ 2) := by
        intro j _; ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      simp only [← Finset.mul_sum]
      rfl
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp only [← Finset.sum_mul, ← Finset.mul_sum]
    change M2 * W - 2 * M1 * M1 + W * M2 = 2 * W * M2 - 2 * M1 ^ 2
    ring
  unfold unnormVar
  change M2 - M1 ^ 2 / W = (∑ i ∈ s, ∑ j ∈ s, w i * w j * (k i - k j) ^ 2) / (2 * W)
  rw [hdouble]
  field_simp

/-- Nonnegativity of unnormalized conditional variance for nonnegative weights. -/
lemma unnormVar_nonneg {ι : Type*} (s : Finset ι) (w k : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) : 0 ≤ unnormVar s w k := by
  have hW_nonneg : 0 ≤ ∑ i ∈ s, w i := Finset.sum_nonneg hw
  rcases eq_or_lt_of_le hW_nonneg with hW0 | hWpos
  · have hzero : ∀ i ∈ s, w i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hw).mp hW0.symm
    unfold unnormVar
    have h1 : ∑ i ∈ s, w i * k i ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hzero i hi, zero_mul]
    have h2 : ∑ i ∈ s, w i * k i = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hzero i hi, zero_mul]
    rw [h1, h2]
    norm_num
  · rw [pairwise_variance_eq s w k hWpos]
    apply div_nonneg
    · apply Finset.sum_nonneg
      intro i hi
      apply Finset.sum_nonneg
      intro j hj
      have hwi : 0 ≤ w i := hw i hi
      have hwj : 0 ≤ w j := hw j hj
      positivity
    · linarith

/-- Finite Cauchy-Schwarz / single-cell conditional Jensen inequality:
`(∑ w_i k_i)^2 / (∑ w_i) ≤ ∑ w_i k_i^2` for nonnegative weights. -/
lemma sq_sum_div_le_sum_sq {ι : Type*} (s : Finset ι) (w k : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * k i) ^ 2 / (∑ i ∈ s, w i) ≤ ∑ i ∈ s, w i * k i ^ 2 := by
  have h := unnormVar_nonneg s w k hw
  unfold unnormVar at h
  linarith

/-- Minimum squared prediction risk identity: for any constant predictor `c`,
`unnormVar s w k ≤ ∑ w_i (k_i - c)^2`, with equality at the weighted mean. -/
lemma unnormVar_le_sq_risk {ι : Type*} (s : Finset ι) (w k : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (c : ℝ) :
    unnormVar s w k ≤ ∑ i ∈ s, w i * (k i - c) ^ 2 := by
  have hW_nonneg : 0 ≤ ∑ i ∈ s, w i := Finset.sum_nonneg hw
  rcases eq_or_lt_of_le hW_nonneg with hW0 | hWpos
  · have hzero : ∀ i ∈ s, w i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hw).mp hW0.symm
    unfold unnormVar
    have h1 : ∑ i ∈ s, w i * k i ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hzero i hi, zero_mul]
    have h2 : ∑ i ∈ s, w i * k i = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hzero i hi, zero_mul]
    have h3 : ∑ i ∈ s, w i * (k i - c) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hzero i hi, zero_mul]
    rw [h1, h2, h3]
    norm_num
  · set W := ∑ i ∈ s, w i
    set M1 := ∑ i ∈ s, w i * k i
    set M2 := ∑ i ∈ s, w i * k i ^ 2
    have hW0 : W ≠ 0 := ne_of_gt hWpos
    have hexp : ∑ i ∈ s, w i * (k i - c) ^ 2 = M2 - 2 * c * M1 + c ^ 2 * W := by
      have hterm : ∀ i ∈ s,
          w i * (k i - c) ^ 2 = w i * k i ^ 2 - 2 * c * (w i * k i) + c ^ 2 * w i := by
        intro i _; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      simp only [← Finset.mul_sum]
      rfl
    have hdiff :
        ∑ i ∈ s, w i * (k i - c) ^ 2 - unnormVar s w k = W * (c - M1 / W) ^ 2 := by
      rw [hexp]
      unfold unnormVar
      change M2 - 2 * c * M1 + c ^ 2 * W - (M2 - M1 ^ 2 / W) = W * (c - M1 / W) ^ 2
      field_simp
      ring
    have hsq : 0 ≤ W * (c - M1 / W) ^ 2 := mul_nonneg (le_of_lt hWpos) (sq_nonneg _)
    linarith

lemma sq_risk_at_mean_eq_unnormVar {ι : Type*} (s : Finset ι) (w k : ι → ℝ)
    (hW : 0 < ∑ i ∈ s, w i) :
    ∑ i ∈ s, w i * (k i - (∑ j ∈ s, w j * k j) / (∑ j ∈ s, w j)) ^ 2 =
      unnormVar s w k := by
  set W := ∑ i ∈ s, w i
  set M1 := ∑ i ∈ s, w i * k i
  set M2 := ∑ i ∈ s, w i * k i ^ 2
  set c := M1 / W
  have hW0 : W ≠ 0 := ne_of_gt hW
  have hexp : ∑ i ∈ s, w i * (k i - c) ^ 2 = M2 - 2 * c * M1 + c ^ 2 * W := by
    have hterm : ∀ i ∈ s,
        w i * (k i - c) ^ 2 = w i * k i ^ 2 - 2 * c * (w i * k i) + c ^ 2 * w i := by
      intro i _; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp only [← Finset.mul_sum]
    rfl
  rw [hexp]
  unfold unnormVar
  change M2 - 2 * (M1 / W) * M1 + (M1 / W) ^ 2 * W = M2 - M1 ^ 2 / W
  field_simp
  ring

/-- Adding nonnegative mass can only increase the unnormalized conditional variance. -/
lemma unnormVar_mono_subset {ι : Type*} {s t : Finset ι} (hst : s ⊆ t) (w k : ι → ℝ)
    (hw : ∀ i ∈ t, 0 ≤ w i) : unnormVar s w k ≤ unnormVar t w k := by
  have hWt_nonneg : 0 ≤ ∑ i ∈ t, w i := Finset.sum_nonneg hw
  rcases eq_or_lt_of_le hWt_nonneg with hWt0 | hWtpos
  · have hzero : ∀ i ∈ t, w i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hw).mp hWt0.symm
    unfold unnormVar
    have hs1 : ∑ i ∈ s, w i * k i ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hzero i (hst hi), zero_mul]
    have hs2 : ∑ i ∈ s, w i * k i = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hzero i (hst hi), zero_mul]
    have ht1 : ∑ i ∈ t, w i * k i ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hzero i hi, zero_mul]
    have ht2 : ∑ i ∈ t, w i * k i = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hzero i hi, zero_mul]
    rw [hs1, hs2, ht1, ht2]
    norm_num
  · set c := (∑ j ∈ t, w j * k j) / (∑ j ∈ t, w j)
    calc unnormVar s w k
        ≤ ∑ i ∈ s, w i * (k i - c) ^ 2 :=
          unnormVar_le_sq_risk s w k (fun i hi => hw i (hst hi)) c
      _ ≤ ∑ i ∈ t, w i * (k i - c) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hst
            (fun i hi _ => mul_nonneg (hw i hi) (sq_nonneg _))
      _ = unnormVar t w k := sq_risk_at_mean_eq_unnormVar t w k hWtpos

/-- Exact two-point unnormalized variance formula. -/
lemma two_point_unnormVar {w0 w1 m h : ℝ} (hpos : 0 < w0 + w1) :
    w0 * m ^ 2 + w1 * h ^ 2 - (w0 * m + w1 * h) ^ 2 / (w0 + w1) =
      (h - m) ^ 2 * w0 * w1 / (w0 + w1) := by
  have h0 : w0 + w1 ≠ 0 := ne_of_gt hpos
  field_simp
  ring

/-- Unnormalized variance of a singleton set is zero. -/
lemma unnormVar_singleton {ι : Type*} (a : ι) (w k : ι → ℝ) :
    unnormVar ({a} : Finset ι) w k = 0 := by
  unfold unnormVar
  simp only [Finset.sum_singleton]
  by_cases hw : w a = 0
  · simp [hw]
  · field_simp
    ring

/-- Unnormalized variance of a two-element set `{a, b}` (`a ≠ b`). -/
lemma unnormVar_pair {ι : Type*} [DecidableEq ι] {a b : ι} (hab : a ≠ b)
    (w k : ι → ℝ) (hpos : 0 < w a + w b) :
    unnormVar ({a, b} : Finset ι) w k =
      (k b - k a) ^ 2 * w a * w b / (w a + w b) := by
  unfold unnormVar
  rw [Finset.sum_pair hab, Finset.sum_pair hab, Finset.sum_pair hab]
  exact two_point_unnormVar hpos

/-! ### Elementary exponential, hyperbolic sine, and logarithm inequalities -/

lemma one_sub_le_exp_neg (x : ℝ) : 1 - x ≤ Real.exp (-x) := by
  linarith [Real.add_one_le_exp (-x)]

lemma one_sub_exp_neg_le (x : ℝ) : 1 - Real.exp (-x) ≤ x := by
  linarith [one_sub_le_exp_neg x]

lemma four_mul_le_exp_four_sub_one (t : ℝ) : 4 * t ≤ Real.exp (4 * t) - 1 := by
  linarith [Real.add_one_le_exp (4 * t)]

lemma exp_four_sub_one_pos {t : ℝ} (ht : 0 < t) : 0 < Real.exp (4 * t) - 1 := by
  have h1 : 1 < Real.exp (4 * t) := Real.one_lt_exp_iff.mpr (by linarith)
  linarith

lemma exp_neg_two_lt_one {t : ℝ} (ht : 0 < t) : Real.exp (-2 * t) < 1 := by
  exact Real.exp_lt_one_iff.mpr (by linarith)

lemma exp_neg_two_pos (t : ℝ) : 0 < Real.exp (-2 * t) := Real.exp_pos _

/-- Replace the derivative value of a `HasDerivAt` witness by an equal real number. -/
lemma hasDerivAt_of_eq {f : ℝ → ℝ} {f' g' x : ℝ} (h : HasDerivAt f f' x) (heq : f' = g') :
    HasDerivAt f g' x :=
  heq ▸ h

/-- For every `x > 0`, `x < Real.sinh x`, proved via the Mean Value Theorem on
`f(x) = exp x - exp (-x) - 2 x`. -/
lemma lt_sinh_of_pos {x : ℝ} (hx : 0 < x) : x < Real.sinh x := by
  set f : ℝ → ℝ := fun y => Real.exp y - Real.exp (-y) - 2 * y
  set f' : ℝ → ℝ := fun y => Real.exp y + Real.exp (-y) - 2
  have hderiv : ∀ y : ℝ, HasDerivAt f (f' y) y := by
    intro y
    have h1 : HasDerivAt (fun z => Real.exp z) (Real.exp y) y := Real.hasDerivAt_exp y
    have h2 : HasDerivAt (fun z => Real.exp (-z)) (Real.exp (-y) * (-1)) y :=
      (Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_id y).neg
    have h3 : HasDerivAt (fun z => (2 : ℝ) * z) (2 * 1) y :=
      (hasDerivAt_id y).const_mul 2
    have hcomb := (h1.sub h2).sub h3
    refine hasDerivAt_of_eq hcomb ?_
    dsimp [f']
    ring
  have hcont : ContinuousOn f (Set.Icc 0 x) :=
    fun y _ => (hderiv y).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ :=
    exists_hasDerivAt_eq_slope f f' hx hcont (fun y _ => hderiv y)
  have hc_pos : 0 < c := hc.1
  have hexp_gt_one : 1 < Real.exp c := Real.one_lt_exp_iff.mpr hc_pos
  have hexp_pos : 0 < Real.exp c := Real.exp_pos c
  have hf'_pos : 0 < f' c := by
    dsimp [f']
    rw [Real.exp_neg]
    have hsq : 0 < (Real.exp c - 1) ^ 2 := sq_pos_of_pos (by linarith)
    have hid : Real.exp c + (Real.exp c)⁻¹ - 2 = (Real.exp c - 1) ^ 2 / Real.exp c := by
      have h0 : Real.exp c ≠ 0 := ne_of_gt hexp_pos
      field_simp
      ring
    rw [hid]
    exact div_pos hsq hexp_pos
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0, sub_zero, sub_zero] at hslope
  have hfx_pos : 0 < f x := by
    have : 0 < f x / x := by linarith
    have hmul : 0 < f x / x * x := mul_pos this hx
    rw [div_mul_cancel_pos hx] at hmul
    exact hmul
  rw [Real.sinh_eq]
  dsimp [f] at hfx_pos
  linarith

lemma two_mul_div_sinh_lt_one {t : ℝ} (ht : 0 < t) : 2 * t / Real.sinh (2 * t) < 1 := by
  have hsinh : 2 * t < Real.sinh (2 * t) := lt_sinh_of_pos (by linarith)
  have hpos : 0 < Real.sinh (2 * t) := by linarith
  apply div_lt_of_lt_mul_pos hpos
  linarith

/-- `1 / 180 < (Real.log 2) / 2`, proved elementarily from `1 - 1/90 ≤ exp (-1/90)`. -/
lemma one_div_180_lt_half_log_two : (1 : ℝ) / 180 < Real.log 2 / 2 := by
  have h1 : 1 - (1 : ℝ) / 90 ≤ Real.exp (-(1 / 90 : ℝ)) := one_sub_le_exp_neg (1 / 90)
  rw [Real.exp_neg] at h1
  have hexp_pos : 0 < Real.exp (1 / 90 : ℝ) := Real.exp_pos _
  have h2 : ((89 : ℝ) / 90) * Real.exp (1 / 90 : ℝ) ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt hexp_pos)
    have hinv : (Real.exp (1 / 90 : ℝ))⁻¹ * Real.exp (1 / 90 : ℝ) = 1 :=
      inv_mul_cancel₀ (ne_of_gt hexp_pos)
    linarith
  have hexp_lt : Real.exp (1 / 90 : ℝ) < 2 := by linarith
  have hlog : Real.log (Real.exp (1 / 90 : ℝ)) < Real.log 2 :=
    Real.log_lt_log hexp_pos hexp_lt
  rw [Real.log_exp] at hlog
  linarith

end SampledClock

end
