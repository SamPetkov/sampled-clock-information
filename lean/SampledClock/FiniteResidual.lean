import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import SampledClock.Basic
import SampledClock.HoldingTime
import SampledClock.EhrenfestModel
import SampledClock.EhrenfestMoments
import SampledClock.GaussianEnvelope

/-!
# Finite Residual Certificate and Half-Information Bounds

Complete, unconditional formalization of:
- Theorem 6.3 (`thm:finite-residual`, Section 6.3 and Appendix E):
  for every integer `n ≥ 2` and `0 < t ≤ (log 2) / 2` (`λ = n t`),
  - `0 ≤ E_n(t) ≤ T_n(t) ≤ 3 / (2 λ) + 5 / (8 λ^2)` (Eq. `eq:residual-uniform`),
  - `B_n(t) ≤ R_n(λ) ≤ B_n(t) + 3 / (2 λ^2) + 5 / (8 λ^3)` (Eq. `eq:residual-additive`),
  - `B_n(t) ≤ R_n(λ) ≤ B_n(t) * (1 + 3 / λ + 2 / λ^2)` (Eq. `eq:residual-relative`),
  - for `λ ≥ 1`, `E_n(t) ≤ 17 / (8 λ)` and `R_n(λ) ≤ B_n(t) + 17 / (8 λ^2)`,
  - exact sharp relative width `T_n(t) / (λ B_n(t)) = r^2 𝒱_n(p) / (d e^2 ν h)`
    (Eq. `eq:residual-relative-sharp`).
- Corollary D.1 (`cor:finite-poisson-comparison`, Ehrenfest half-information bounds):
  for `n ≥ 2`, `1 ≤ λ`, `t = λ / n ≤ (log 2) / 2`,
  - `1/2 - 3 t - 1 / (4 λ) ≤ λ B_n(t) ≤ λ R_n(λ) ≤ 1/2 + 17 / (8 λ)`
    (Eq. `eq:finite-half-one-sided`),
  - `|λ R_n(λ) - 1/2| ≤ 3 t + 17 / (8 λ)` (Eq. `eq:finite-half-information`),
  - exact 10%-region arithmetic check for `n ≥ 25650`, `285/2 ≤ λ ≤ n / 180`
    (Eq. `eq:finite-poisson-ten-percent`).
- Theorem 7.1 (`thm:relative`, Eq. `eq:relativeboundary`) boundary factor:
  `2 g(t) = (2 t / sinh(2 t))^2 ((1 - p)^2 + p^2) < 1` for every `t > 0`.
- Appendix D (`finite_certificate_proofs.tex`) two-step return-probability average
  `𝔼[r_i] = (1 + 1/n) / 2` (Eq. `eq:finite-return`) and two-mass risk lower bound.

Author: Samuil Petkov.
-/

noncomputable section

namespace SampledClock

open scoped Classical


/-! ### Residual definition and explicit certificate `T_n(t)` -/

/-- Endpoint-score residual `E_n(t) = λ (R_n(λ) - B_n(t))` (`λ = n t`, Eq. `eq:residual-E`). -/
def En (n : ℕ) (t : ℝ) : ℝ :=
  (n : ℝ) * t * (ehrenfestRetained n t - Bn n t)

/-- Explicit residual upper certificate `T_n(t) = γ^2 r^2 𝒱_n(p) / (d^2 e^2)`
(Eq. `eq:residual-T`). -/
def Tn (n : ℕ) (t : ℝ) : ℝ :=
  let p := pOfTime t
  gammaOfTime t ^ 2 * rOfP p ^ 2 * VPoly n p / (dOfNP n p ^ 2 * eOfNP n p ^ 2)

/-- Small-time parameter estimates on `0 < t ≤ (log 2) / 2` (Appendix E). -/
lemma small_time_params {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ Real.log 2 / 2) :
    let p := pOfTime t
    0 < p ∧ p ≤ 1 / 4 ∧ 0 < wOfP p ∧ wOfP p ≤ 3 / 16 ∧
    5 / 8 ≤ hOfP p ∧ hOfP p ≤ 1 ∧ 1 / 2 ≤ rOfP p ∧ rOfP p < hOfP p := by
  intro p
  have hp0 : 0 < p := pOfTime_pos ht0
  have hexp_ge : (1 / 2 : ℝ) ≤ Real.exp (-2 * t) := by
    have harg : -Real.log 2 ≤ -2 * t := by linarith
    have hmono := Real.exp_le_exp.mpr harg
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hmono
    linarith
  have hp1 : p ≤ 1 / 4 := by
    unfold p pOfTime
    linarith
  have hw0 : 0 < wOfP p := wOfP_pos hp0 (by linarith)
  have hw1 : wOfP p ≤ 3 / 16 := by
    unfold wOfP
    have : 3 / 16 - p * (1 - p) = (1 / 4 - p) * (3 / 4 - p) := by ring
    nlinarith
  have hh0 : 5 / 8 ≤ hOfP p := by unfold hOfP; linarith
  have hh1 : hOfP p ≤ 1 := by unfold hOfP; linarith
  have hr0 : 1 / 2 ≤ rOfP p := by unfold rOfP; linarith
  have hrh : rOfP p < hOfP p := by
    unfold rOfP hOfP wOfP
    have hsq : 0 < p ^ 2 := sq_pos_of_pos hp0
    linarith
  exact ⟨hp0, hp1, hw0, hw1, hh0, hh1, hr0, hrh⟩

/-- Exact conditional-Jensen bound `0 ≤ E_n(t) ≤ T_n(t)` (Appendix E). -/
theorem En_le_Tn {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ Real.log 2 / 2) :
    0 ≤ En n t ∧ En n t ≤ Tn n t := by
  have hn1 : 1 ≤ n := by omega
  set p := pOfTime t
  obtain ⟨hp0, hp1, hw0, hw1, _, _, _, _⟩ := small_time_params ht0 ht1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnu_pos : 0 < nuOfNP n p := mul_pos hn_pos hw0
  have he_pos : 0 < eOfNP n p := by
    unfold eOfNP
    linarith
  have horth := orthogonal_decomposition_Rn hn1 ht0
  have hEn_eq : En n t =
      (gammaOfTime t ^ 2 * rOfP p ^ 2 / dOfNP n p ^ 2) * condSqNorm n p (H2Val p) := by
    unfold En
    change (n : ℝ) * t * (ehrenfestRetained n t - Bn n t) = _
    linarith
  have hH2_le : condSqNorm n p (H2Val p) ≤ VPoly n p / eOfNP n p ^ 2 := by
    have hZ_eq : condSqNorm n p (ZVal p) = eOfNP n p ^ 2 * condSqNorm n p (H2Val p) := by
      unfold condSqNorm
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      rw [residual_control_cell_identity n p i j]
      ring
    have hjensen := condSqNorm_le_configExp_sq n hp0 (by linarith) (ZVal p)
    rw [exp_Z_sq, hZ_eq] at hjensen
    apply le_div_of_mul_le_pos (sq_pos_of_pos he_pos)
    linarith
  constructor
  · rw [hEn_eq]
    have h1 : 0 ≤ gammaOfTime t ^ 2 * rOfP p ^ 2 / dOfNP n p ^ 2 := by positivity
    have h2 : 0 ≤ condSqNorm n p (H2Val p) := condSqNorm_nonneg n hp0 (by linarith) (H2Val p)
    exact mul_nonneg h1 h2
  · rw [hEn_eq]
    have h1 : 0 ≤ gammaOfTime t ^ 2 * rOfP p ^ 2 / dOfNP n p ^ 2 := by positivity
    calc (gammaOfTime t ^ 2 * rOfP p ^ 2 / dOfNP n p ^ 2) * condSqNorm n p (H2Val p)
        ≤ (gammaOfTime t ^ 2 * rOfP p ^ 2 / dOfNP n p ^ 2) * (VPoly n p / eOfNP n p ^ 2) :=
          mul_le_mul_of_nonneg_left hH2_le h1
      _ = Tn n t := by unfold Tn; ring

/-- Exact sharp relative interval width `T_n(t) / (λ B_n(t)) = r^2 𝒱_n(p) / (d e^2 ν h)`
(Theorem 6.3, Eq. `eq:residual-relative-sharp`). -/
theorem finite_residual_relative_sharp {n : ℕ} (hn : 2 ≤ n) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ Real.log 2 / 2) :
    let p := pOfTime t
    Tn n t / ((n : ℝ) * t * Bn n t) =
      rOfP p ^ 2 * VPoly n p / (dOfNP n p * eOfNP n p ^ 2 * nuOfNP n p * hOfP p) := by
  intro p
  have hn1 : 1 ≤ n := by omega
  obtain ⟨hp0, hp1, hw0, hw1, hh0, _, _, _⟩ := small_time_params ht0 ht1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnu_pos : 0 < nuOfNP n p := mul_pos hn_pos hw0
  have hd_pos : 0 < dOfNP n p := dOfNP_pos hn1 hp0 (by linarith)
  have he_pos : 0 < eOfNP n p := by unfold eOfNP; linarith
  have hγ_pos : 0 < gammaOfTime t := gammaOfTime_pos ht0
  have hh_pos : 0 < hOfP p := by linarith
  have hnu0 : nuOfNP n p ≠ 0 := ne_of_gt hnu_pos
  have hd0 : dOfNP n p ≠ 0 := ne_of_gt hd_pos
  have he0 : eOfNP n p ≠ 0 := ne_of_gt he_pos
  have hγ0 : gammaOfTime t ≠ 0 := ne_of_gt hγ_pos
  have hh0' : hOfP p ≠ 0 := ne_of_gt hh_pos
  rw [Bn_eq_gamma_sq hn1 ht0]
  unfold Tn
  change (gammaOfTime t ^ 2 * rOfP p ^ 2 * VPoly n p / (dOfNP n p ^ 2 * eOfNP n p ^ 2)) /
      (gammaOfTime t ^ 2 * nuOfNP n p * hOfP p / dOfNP n p) =
    rOfP p ^ 2 * VPoly n p / (dOfNP n p * eOfNP n p ^ 2 * nuOfNP n p * hOfP p)
  field_simp

/-- Polynomial upper bound `𝒱_n(p) ≤ 2 ν^2 (5 + 12 ν)` for `n ≥ 2` and `0 < p ≤ 1/4`. -/
private lemma VPoly_le_quad {n : ℕ} (hn : 2 ≤ n) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 4) :
    VPoly n p ≤ 2 * nuOfNP n p ^ 2 * (5 + 12 * nuOfNP n p) := by
  have hw0 : 0 < wOfP p := wOfP_pos hp0 (by linarith)
  have hh0 : 0 < hOfP p := hOfP_pos
  have hh1 : hOfP p ≤ 1 := by unfold hOfP; linarith
  have hr0 : 0 < rOfP p := rOfP_pos (by linarith)
  have hr1 : rOfP p ≤ 1 := by unfold rOfP; linarith
  have hr2_le : rOfP p ^ 2 ≤ 1 := by nlinarith
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hbr1 : hOfP p ^ 2 ≤ 1 := by nlinarith
  have hbr2 : 4 * hOfP p * rOfP p ^ 2 ≤ 4 := by nlinarith
  have hbr3 : ((n : ℝ) - 2) * wOfP p * hOfP p ≤ nuOfNP n p := by
    unfold nuOfNP
    have h1 : ((n : ℝ) - 2) * wOfP p ≤ (n : ℝ) * wOfP p := by nlinarith
    have h2 : 0 ≤ ((n : ℝ) - 2) * wOfP p := by nlinarith
    nlinarith
  have hbr4 : (11 * (n : ℝ) - 14) * wOfP p * rOfP p ^ 2 ≤ 11 * nuOfNP n p := by
    unfold nuOfNP
    have h1 : (11 * (n : ℝ) - 14) * wOfP p ≤ 11 * (n : ℝ) * wOfP p := by nlinarith
    have h2 : 0 ≤ (11 * (n : ℝ) - 14) * wOfP p := by nlinarith
    nlinarith
  have hbr_nn : 0 ≤ hOfP p ^ 2 + 4 * hOfP p * rOfP p ^ 2 +
      ((n : ℝ) - 2) * wOfP p * hOfP p + (11 * (n : ℝ) - 14) * wOfP p * rOfP p ^ 2 := by
    have h3 : 0 ≤ ((n : ℝ) - 2) * wOfP p * hOfP p :=
      mul_nonneg (mul_nonneg (by linarith) (le_of_lt hw0)) (le_of_lt hh0)
    have h4 : 0 ≤ (11 * (n : ℝ) - 14) * wOfP p * rOfP p ^ 2 :=
      mul_nonneg (mul_nonneg (by linarith) (le_of_lt hw0)) (sq_nonneg _)
    have h2 : 0 ≤ 4 * hOfP p * rOfP p ^ 2 := by positivity
    have h1 : 0 ≤ hOfP p ^ 2 := sq_nonneg _
    linarith
  have hbr_le : hOfP p ^ 2 + 4 * hOfP p * rOfP p ^ 2 +
      ((n : ℝ) - 2) * wOfP p * hOfP p + (11 * (n : ℝ) - 14) * wOfP p * rOfP p ^ 2 ≤
      5 + 12 * nuOfNP n p := by linarith
  have hpre_nn : 0 ≤ 2 * (n : ℝ) * ((n : ℝ) - 1) * wOfP p ^ 2 :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
  have hpre_le : 2 * (n : ℝ) * ((n : ℝ) - 1) * wOfP p ^ 2 ≤ 2 * nuOfNP n p ^ 2 := by
    unfold nuOfNP
    have : 2 * ((n : ℝ) * wOfP p) ^ 2 - 2 * (n : ℝ) * ((n : ℝ) - 1) * wOfP p ^ 2 =
        2 * (n : ℝ) * wOfP p ^ 2 := by ring
    have hnn : 0 ≤ 2 * (n : ℝ) * wOfP p ^ 2 := by positivity
    linarith
  unfold VPoly
  calc 2 * (n : ℝ) * ((n : ℝ) - 1) * wOfP p ^ 2 *
        (hOfP p ^ 2 + 4 * hOfP p * rOfP p ^ 2 +
          ((n : ℝ) - 2) * wOfP p * hOfP p + (11 * (n : ℝ) - 14) * wOfP p * rOfP p ^ 2)
      ≤ 2 * nuOfNP n p ^ 2 *
        (hOfP p ^ 2 + 4 * hOfP p * rOfP p ^ 2 +
          ((n : ℝ) - 2) * wOfP p * hOfP p + (11 * (n : ℝ) - 14) * wOfP p * rOfP p ^ 2) :=
        mul_le_mul_of_nonneg_right hpre_le hbr_nn
    _ ≤ 2 * nuOfNP n p ^ 2 * (5 + 12 * nuOfNP n p) :=
        mul_le_mul_of_nonneg_left hbr_le (by positivity)

/-- Theorem 6.3 (`thm:finite-residual`, Eqs. `eq:residual-uniform`–`eq:residual-relative`):
for every integer `n ≥ 2` and `0 < t ≤ (log 2) / 2`, with `λ = n t`:
1. `0 ≤ E_n(t) ≤ T_n(t) ≤ 3 / (2 λ) + 5 / (8 λ^2)`,
2. `B_n(t) ≤ R_n(λ) ≤ B_n(t) + 3 / (2 λ^2) + 5 / (8 λ^3)`,
3. `B_n(t) ≤ R_n(λ) ≤ B_n(t) * (1 + 3 / λ + 2 / λ^2)`. -/
theorem finite_residual_bounds {n : ℕ} (hn : 2 ≤ n) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ Real.log 2 / 2) :
    let lam := (n : ℝ) * t
    (0 ≤ En n t ∧ En n t ≤ Tn n t ∧ Tn n t ≤ 3 / (2 * lam) + 5 / (8 * lam ^ 2)) ∧
    (Bn n t ≤ ehrenfestRetained n t ∧
      ehrenfestRetained n t ≤ Bn n t + 3 / (2 * lam ^ 2) + 5 / (8 * lam ^ 3)) ∧
    (Bn n t ≤ ehrenfestRetained n t ∧
      ehrenfestRetained n t ≤ Bn n t * (1 + 3 / lam + 2 / lam ^ 2)) := by
  intro lam
  have hn1 : 1 ≤ n := by omega
  set p := pOfTime t
  obtain ⟨hp0, hp1, hw0, hw1, hh0, _, hr0, hrh⟩ := small_time_params ht0 ht1
  have hh_pos : 0 < hOfP p := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlam_pos : 0 < lam := mul_pos hn_pos ht0
  have hnu_pos : 0 < nuOfNP n p := mul_pos hn_pos hw0
  have hγ_pos : 0 < gammaOfTime t := gammaOfTime_pos ht0
  have hγ_lt : gammaOfTime t < 1 := gammaOfTime_lt_one ht0
  have hr_lt : rOfP p < 1 := by unfold rOfP; linarith
  have hd_ge : 2 * nuOfNP n p ≤ dOfNP n p := by
    unfold dOfNP; linarith [sq_nonneg (rOfP p)]
  have he_ge : 2 * nuOfNP n p ≤ eOfNP n p := by
    unfold eOfNP; linarith
  have hd_pos : 0 < dOfNP n p := by linarith
  have he_pos : 0 < eOfNP n p := by linarith
  have hV := VPoly_le_quad hn hp0 hp1
  have hEnTn := En_le_Tn hn ht0 ht1
  -- Key identity: ν = λ * r / γ
  have hnu_eq : nuOfNP n p = lam * rOfP p / gammaOfTime t := by
    unfold nuOfNP gammaOfTime lam
    have hw0' : wOfP (pOfTime t) ≠ 0 := ne_of_gt hw0
    have hr0' : rOfP (pOfTime t) ≠ 0 := by linarith
    have ht0' : t ≠ 0 := ne_of_gt ht0
    dsimp only [p]
    field_simp
  -- Part 1: T_n(t) ≤ 3 / (2 λ) + 5 / (8 λ^2)
  have hTn_nu : Tn n t ≤ gammaOfTime t ^ 2 * rOfP p ^ 2 *
      (3 / (2 * nuOfNP n p) + 5 / (8 * nuOfNP n p ^ 2)) := by
    unfold Tn
    have hden_le : 16 * nuOfNP n p ^ 4 ≤ dOfNP n p ^ 2 * eOfNP n p ^ 2 := by
      have hd2 : 4 * nuOfNP n p ^ 2 ≤ dOfNP n p ^ 2 := by
        rw [show 4 * nuOfNP n p ^ 2 = (2 * nuOfNP n p) ^ 2 by ring]
        exact pow_le_pow_left₀ (by linarith) hd_ge 2
      have he2 : 4 * nuOfNP n p ^ 2 ≤ eOfNP n p ^ 2 := by
        rw [show 4 * nuOfNP n p ^ 2 = (2 * nuOfNP n p) ^ 2 by ring]
        exact pow_le_pow_left₀ (by linarith) he_ge 2
      calc 16 * nuOfNP n p ^ 4
          = (4 * nuOfNP n p ^ 2) * (4 * nuOfNP n p ^ 2) := by ring
        _ ≤ dOfNP n p ^ 2 * eOfNP n p ^ 2 :=
            mul_le_mul hd2 he2 (by positivity) (sq_nonneg _)
    have hnum_le : gammaOfTime t ^ 2 * rOfP p ^ 2 * VPoly n p ≤
        gammaOfTime t ^ 2 * rOfP p ^ 2 * (2 * nuOfNP n p ^ 2 * (5 + 12 * nuOfNP n p)) :=
      mul_le_mul_of_nonneg_left hV (by positivity)
    have hnum_nn : 0 ≤ gammaOfTime t ^ 2 * rOfP p ^ 2 * (2 * nuOfNP n p ^ 2 * (5 + 12 * nuOfNP n p)) := by
      positivity
    have h1 : gammaOfTime t ^ 2 * rOfP p ^ 2 * VPoly n p / (dOfNP n p ^ 2 * eOfNP n p ^ 2) ≤
        gammaOfTime t ^ 2 * rOfP p ^ 2 * (2 * nuOfNP n p ^ 2 * (5 + 12 * nuOfNP n p)) /
          (16 * nuOfNP n p ^ 4) :=
      div_le_div_of_mul_le_pos (by positivity) (by positivity)
        (mul_le_mul hnum_le hden_le (by positivity) hnum_nn)
    have h2 : gammaOfTime t ^ 2 * rOfP p ^ 2 * (2 * nuOfNP n p ^ 2 * (5 + 12 * nuOfNP n p)) /
        (16 * nuOfNP n p ^ 4) =
        gammaOfTime t ^ 2 * rOfP p ^ 2 * (3 / (2 * nuOfNP n p) + 5 / (8 * nuOfNP n p ^ 2)) := by
      have hnu0 : nuOfNP n p ≠ 0 := ne_of_gt hnu_pos
      field_simp
      ring
    linarith
  have hTn_lam : Tn n t ≤ 3 / (2 * lam) + 5 / (8 * lam ^ 2) := by
    have hrew : gammaOfTime t ^ 2 * rOfP p ^ 2 *
        (3 / (2 * nuOfNP n p) + 5 / (8 * nuOfNP n p ^ 2)) =
        3 * gammaOfTime t ^ 3 * rOfP p / (2 * lam) + 5 * gammaOfTime t ^ 4 / (8 * lam ^ 2) := by
      rw [hnu_eq]
      have hlam0 : lam ≠ 0 := ne_of_gt hlam_pos
      have hr0' : rOfP p ≠ 0 := by linarith
      have hγ0 : gammaOfTime t ≠ 0 := ne_of_gt hγ_pos
      field_simp
    have hγ3 : gammaOfTime t ^ 3 ≤ 1 := pow_le_one₀ (le_of_lt hγ_pos) (le_of_lt hγ_lt)
    have hγ3r : gammaOfTime t ^ 3 * rOfP p ≤ 1 := by
      calc gammaOfTime t ^ 3 * rOfP p
          ≤ 1 * 1 := mul_le_mul hγ3 (le_of_lt hr_lt) (by linarith) zero_le_one
        _ = 1 := one_mul 1
    have hγ4 : gammaOfTime t ^ 4 ≤ 1 := pow_le_one₀ (le_of_lt hγ_pos) (le_of_lt hγ_lt)
    have hb1 : 3 * gammaOfTime t ^ 3 * rOfP p / (2 * lam) ≤ 3 / (2 * lam) := by
      apply div_le_div_of_mul_le_pos (by positivity) (by positivity)
      have h3 : 3 * gammaOfTime t ^ 3 * rOfP p ≤ 3 := by rw [mul_assoc]; linarith
      exact mul_le_mul_of_nonneg_right h3 (by positivity)
    have hb2 : 5 * gammaOfTime t ^ 4 / (8 * lam ^ 2) ≤ 5 / (8 * lam ^ 2) := by
      apply div_le_div_of_mul_le_pos (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  -- Part 2: additive bound on R_n
  have hadd : Bn n t ≤ ehrenfestRetained n t ∧
      ehrenfestRetained n t ≤ Bn n t + 3 / (2 * lam ^ 2) + 5 / (8 * lam ^ 3) := by
    refine ⟨(finite_certificate_endpoint_bounds hn1 ht0).1, ?_⟩
    have hEn_le : En n t ≤ 3 / (2 * lam) + 5 / (8 * lam ^ 2) := le_trans hEnTn.2 hTn_lam
    unfold En at hEn_le
    change lam * (ehrenfestRetained n t - Bn n t) ≤ 3 / (2 * lam) + 5 / (8 * lam ^ 2) at hEn_le
    have hdiv : ehrenfestRetained n t - Bn n t ≤ (3 / (2 * lam) + 5 / (8 * lam ^ 2)) / lam := by
      apply le_div_of_mul_le_pos hlam_pos
      linarith
    have hsimp : (3 / (2 * lam) + 5 / (8 * lam ^ 2)) / lam =
        3 / (2 * lam ^ 2) + 5 / (8 * lam ^ 3) := by
      have hlam0 : lam ≠ 0 := ne_of_gt hlam_pos
      field_simp
      try ring
    linarith
  -- Part 3: relative bound on R_n
  have hrel : Bn n t ≤ ehrenfestRetained n t ∧
      ehrenfestRetained n t ≤ Bn n t * (1 + 3 / lam + 2 / lam ^ 2) := by
    refine ⟨hadd.1, ?_⟩
    have hBpos : 0 < Bn n t := Bn_pos hn1 ht0
    have hlamB_pos : 0 < lam * Bn n t := mul_pos hlam_pos hBpos
    have hsharp := finite_residual_relative_sharp hn ht0 ht1
    have hden_ge : 8 * nuOfNP n p ^ 4 * hOfP p ≤ dOfNP n p * eOfNP n p ^ 2 * nuOfNP n p * hOfP p := by
      have he2 : 4 * nuOfNP n p ^ 2 ≤ eOfNP n p ^ 2 := by
        rw [show 4 * nuOfNP n p ^ 2 = (2 * nuOfNP n p) ^ 2 by ring]
        exact pow_le_pow_left₀ (by linarith) he_ge 2
      have hde2 : 8 * nuOfNP n p ^ 3 ≤ dOfNP n p * eOfNP n p ^ 2 := by
        calc 8 * nuOfNP n p ^ 3
            = (2 * nuOfNP n p) * (4 * nuOfNP n p ^ 2) := by ring
          _ ≤ dOfNP n p * eOfNP n p ^ 2 :=
              mul_le_mul hd_ge he2 (by positivity) (le_of_lt hd_pos)
      have h1 : 8 * nuOfNP n p ^ 4 ≤ dOfNP n p * eOfNP n p ^ 2 * nuOfNP n p := by
        calc 8 * nuOfNP n p ^ 4
            = (8 * nuOfNP n p ^ 3) * nuOfNP n p := by ring
          _ ≤ dOfNP n p * eOfNP n p ^ 2 * nuOfNP n p :=
              mul_le_mul_of_nonneg_right hde2 (le_of_lt hnu_pos)
      exact mul_le_mul_of_nonneg_right h1 (le_of_lt hh_pos)
    have hratio_nu : Tn n t / (lam * Bn n t) ≤
        rOfP p ^ 2 * (2 * nuOfNP n p ^ 2 * (5 + 12 * nuOfNP n p)) / (8 * nuOfNP n p ^ 4 * hOfP p) := by
      rw [hsharp]
      have hnum_le : rOfP p ^ 2 * VPoly n p ≤
          rOfP p ^ 2 * (2 * nuOfNP n p ^ 2 * (5 + 12 * nuOfNP n p)) :=
        mul_le_mul_of_nonneg_left hV (sq_nonneg _)
      have hnum_nn : 0 ≤ rOfP p ^ 2 * (2 * nuOfNP n p ^ 2 * (5 + 12 * nuOfNP n p)) := by positivity
      exact div_le_div_of_mul_le_pos (by positivity) (by positivity)
        (mul_le_mul hnum_le hden_ge (by positivity) hnum_nn)
    have hratio_lam : rOfP p ^ 2 * (2 * nuOfNP n p ^ 2 * (5 + 12 * nuOfNP n p)) /
        (8 * nuOfNP n p ^ 4 * hOfP p) =
        3 * gammaOfTime t * rOfP p / (hOfP p * lam) +
          5 * gammaOfTime t ^ 2 / (4 * hOfP p * lam ^ 2) := by
      rw [hnu_eq]
      have hlam0 : lam ≠ 0 := ne_of_gt hlam_pos
      have hr0' : rOfP p ≠ 0 := by linarith
      have hγ0 : gammaOfTime t ≠ 0 := ne_of_gt hγ_pos
      have hh0' : hOfP p ≠ 0 := by linarith
      field_simp
      try ring
    have hterm1 : 3 * gammaOfTime t * rOfP p / (hOfP p * lam) ≤ 3 / lam := by
      apply div_le_div_of_mul_le_pos (by positivity) hlam_pos
      have hγr : gammaOfTime t * rOfP p ≤ hOfP p := by
        calc gammaOfTime t * rOfP p
            ≤ 1 * rOfP p := mul_le_mul_of_nonneg_right (le_of_lt hγ_lt) (by linarith)
          _ = rOfP p := one_mul _
          _ ≤ hOfP p := le_of_lt hrh
      calc 3 * gammaOfTime t * rOfP p * lam
          = (gammaOfTime t * rOfP p) * (3 * lam) := by ring
        _ ≤ hOfP p * (3 * lam) := mul_le_mul_of_nonneg_right hγr (by positivity)
        _ = 3 * (hOfP p * lam) := by ring
    have hterm2 : 5 * gammaOfTime t ^ 2 / (4 * hOfP p * lam ^ 2) ≤ 2 / lam ^ 2 := by
      apply div_le_div_of_mul_le_pos (by positivity) (sq_pos_of_pos hlam_pos)
      have hγ2 : gammaOfTime t ^ 2 ≤ 1 := pow_le_one₀ (le_of_lt hγ_pos) (le_of_lt hγ_lt)
      have h58 : 5 * gammaOfTime t ^ 2 ≤ 8 * hOfP p := by linarith
      calc 5 * gammaOfTime t ^ 2 * lam ^ 2
          ≤ (8 * hOfP p) * lam ^ 2 := mul_le_mul_of_nonneg_right h58 (sq_nonneg _)
        _ = 2 * (4 * hOfP p * lam ^ 2) := by ring
    have hTn_rel : Tn n t / (lam * Bn n t) ≤ 3 / lam + 2 / lam ^ 2 := by linarith
    have hTn_mul : Tn n t ≤ (3 / lam + 2 / lam ^ 2) * (lam * Bn n t) := by
      have h1 := mul_le_mul_of_nonneg_right hTn_rel (le_of_lt hlamB_pos)
      rw [div_mul_cancel_pos hlamB_pos] at h1
      exact h1
    have hEn_mul : lam * (ehrenfestRetained n t - Bn n t) ≤ (3 / lam + 2 / lam ^ 2) * (lam * Bn n t) :=
      le_trans hEnTn.2 hTn_mul
    have hle_R : lam * ehrenfestRetained n t ≤ lam * (Bn n t * (1 + 3 / lam + 2 / lam ^ 2)) := by
      linarith
    have hdiv := div_le_of_le_mul_pos hlam_pos
      (by linarith : lam * ehrenfestRetained n t ≤ Bn n t * (1 + 3 / lam + 2 / lam ^ 2) * lam)
    have hcancel : lam * ehrenfestRetained n t / lam = ehrenfestRetained n t := by
      have hlam0 : lam ≠ 0 := ne_of_gt hlam_pos
      field_simp
    linarith
  exact ⟨⟨hEnTn.1, hEnTn.2, hTn_lam⟩, hadd, hrel⟩

/-- Theorem 6.3 (`λ ≥ 1` simplification):
for `n ≥ 2`, `0 < t ≤ (log 2) / 2`, and `λ = n t ≥ 1`,
`E_n(t) ≤ 17 / (8 λ)` and `R_n(λ) ≤ B_n(t) + 17 / (8 λ^2)`. -/
theorem finite_residual_lam_ge_one {n : ℕ} (hn : 2 ≤ n) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ Real.log 2 / 2) (hlam1 : 1 ≤ (n : ℝ) * t) :
    let lam := (n : ℝ) * t
    En n t ≤ 17 / (8 * lam) ∧ ehrenfestRetained n t ≤ Bn n t + 17 / (8 * lam ^ 2) := by
  intro lam
  have hlam_pos : 0 < lam := by linarith
  have hb := finite_residual_bounds hn ht0 ht1
  have h1 : 5 / (8 * lam ^ 2) ≤ 5 / (8 * lam) :=
    div_le_div_of_mul_le_pos (by positivity) (by positivity) (by nlinarith)
  have h2 : 5 / (8 * lam ^ 3) ≤ 5 / (8 * lam ^ 2) :=
    div_le_div_of_mul_le_pos (by positivity) (by positivity) (by nlinarith)
  have hsum1 : 3 / (2 * lam) + 5 / (8 * lam) = 17 / (8 * lam) := by
    have hlam0 : lam ≠ 0 := ne_of_gt hlam_pos
    field_simp; ring
  have hsum2 : 3 / (2 * lam ^ 2) + 5 / (8 * lam ^ 2) = 17 / (8 * lam ^ 2) := by
    have hlam0 : lam ≠ 0 := ne_of_gt hlam_pos
    field_simp; ring
  constructor
  · linarith [hb.1.2.1, hb.1.2.2]
  · linarith [hb.2.1.2]

/-! ### Corollary D.1 (`cor:finite-poisson-comparison`): Ehrenfest half-information bounds -/

/-- Elementary Gaussian-benchmark gap `0 ≤ 1/2 - g(t) ≤ 3 t` for every `t > 0`
(Appendix E, proof of Corollary D.1). -/
lemma half_sub_gBench_bounds {t : ℝ} (ht : 0 < t) :
    0 ≤ 1 / 2 - gBench t ∧ 1 / 2 - gBench t ≤ 3 * t := by
  rw [gBench_eq_half_gamma_sq_h ht]
  set p := pOfTime t
  have hp0 := pOfTime_pos ht
  have hp1 : p < 1 / 2 := pOfTime_lt_half
  have hγ0 := gammaOfTime_pos ht
  have hγ1 := gammaOfTime_lt_one ht
  have hγ_ge := rOfP_le_gammaOfTime ht
  have hr0 := rOfP_pos hp1
  have hh0 : 0 < hOfP p := hOfP_pos
  have hh1 : hOfP p ≤ 1 := by unfold hOfP; linarith [wOfP_pos hp0 (by linarith)]
  have hγ2_le : gammaOfTime t ^ 2 ≤ 1 := by nlinarith
  have h1r2 : 1 - rOfP p ^ 2 ≤ 4 * t := by
    rw [← exp_neg_four_eq_r_sq]
    have h := one_sub_exp_neg_le (4 * t)
    rwa [show -(4 * t) = -4 * t by ring] at h
  have h1γ2 : 1 - gammaOfTime t ^ 2 ≤ 4 * t := by
    have : rOfP p ^ 2 ≤ gammaOfTime t ^ 2 := by nlinarith
    linarith
  have h1h : 1 - hOfP p ≤ 2 * t := by
    unfold hOfP
    have h2w : 2 * wOfP p = (1 - rOfP p ^ 2) / 2 := by
      have := rOfP_sq_eq p; linarith
    linarith
  constructor
  · nlinarith
  · have hident : 1 / 2 - gammaOfTime t ^ 2 * hOfP p / 2 =
        (1 - gammaOfTime t ^ 2) / 2 + gammaOfTime t ^ 2 * (1 - hOfP p) / 2 := by ring
    have hterm : gammaOfTime t ^ 2 * (1 - hOfP p) ≤ 1 - hOfP p := by nlinarith
    linarith

/-- Corollary D.1 (`cor:finite-poisson-comparison`, Eqs. `eq:finite-half-one-sided` and
`eq:finite-half-information`):
for `n ≥ 2`, `1 ≤ λ`, and `t = λ / n ≤ (log 2) / 2`,
`1/2 - 3 t - 1 / (4 λ) ≤ λ B_n(t) ≤ λ R_n(λ) ≤ 1/2 + 17 / (8 λ)` and
`|λ R_n(λ) - 1/2| ≤ 3 t + 17 / (8 λ)`. -/
theorem finite_half_information_bounds {n : ℕ} (hn : 2 ≤ n) {lam : ℝ}
    (hlam1 : 1 ≤ lam) (ht_le : lam / (n : ℝ) ≤ Real.log 2 / 2) :
    let t := lam / (n : ℝ)
    (1 / 2 - 3 * t - 1 / (4 * lam) ≤ lam * Bn n t ∧
      lam * Bn n t ≤ lam * ehrenfestRetained n t ∧
      lam * ehrenfestRetained n t ≤ 1 / 2 + 17 / (8 * lam)) ∧
    |lam * ehrenfestRetained n t - 1 / 2| ≤ 3 * t + 17 / (8 * lam) := by
  intro t
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlam_pos : 0 < lam := by linarith
  have ht0 : 0 < t := div_pos hlam_pos hn_pos
  have hnt : (n : ℝ) * t = lam := by
    dsimp [t]
    have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    field_simp
  have hg := half_sub_gBench_bounds ht0
  have hBn_g := Bn_eq_gBench_mul_ratio hn1 ht0
  rw [hnt] at hBn_g
  set x : ℝ := (n : ℝ) * (Real.exp (4 * t) - 1)
  have hx_ge : 4 * lam ≤ x := by
    have h4 := four_mul_le_exp_four_sub_one t
    dsimp [x]
    nlinarith
  have hx2_pos : 0 < x + 2 := by linarith
  have hBn_le_half : lam * Bn n t ≤ 1 / 2 := by
    rw [hBn_g]
    have hfrac : gBench t * x / (x + 2) ≤ gBench t := by
      apply div_le_of_le_mul_pos hx2_pos
      have := gBench_pos ht0
      nlinarith
    linarith [hg.1]
  have hlow_B : 1 / 2 - 3 * t - 1 / (4 * lam) ≤ lam * Bn n t := by
    rw [hBn_g]
    have hgap : gBench t - gBench t * x / (x + 2) = 2 * gBench t / (x + 2) := by
      have h0 : x + 2 ≠ 0 := ne_of_gt hx2_pos
      field_simp; ring
    have h2g : 2 * gBench t / (x + 2) ≤ 1 / (4 * lam) := by
      apply div_le_div_of_mul_le_pos hx2_pos (by linarith)
      have h1 : 2 * gBench t ≤ 1 := by linarith [hg.1]
      nlinarith
    linarith [hg.2]
  have hres := finite_residual_lam_ge_one hn ht0 ht_le (by rw [hnt]; exact hlam1)
  have hEn_eq : En n t = lam * ehrenfestRetained n t - lam * Bn n t := by
    unfold En; rw [hnt]; ring
  have hBR : lam * Bn n t ≤ lam * ehrenfestRetained n t := by
    have hle := (finite_certificate_endpoint_bounds hn1 ht0).1
    exact mul_le_mul_of_nonneg_left hle (le_of_lt hlam_pos)
  have hup_R : lam * ehrenfestRetained n t ≤ 1 / 2 + 17 / (8 * lam) := by
    have h1 := hres.1
    rw [hnt] at h1
    linarith
  refine ⟨⟨hlow_B, hBR, hup_R⟩, ?_⟩
  rw [abs_le]
  have h417 : 1 / (4 * lam) ≤ 17 / (8 * lam) :=
    div_le_div_of_mul_le_pos (by positivity) (by positivity) (by nlinarith)
  have h3t_nn : 0 ≤ 3 * t := by linarith
  constructor <;> linarith

/-- Exact 10%-region arithmetic certificate from Corollary D.1 (Eq. `eq:finite-poisson-ten-percent`):
for `n ≥ 25650` and `285 / 2 ≤ λ ≤ n / 180`, we have `λ / n < (log 2) / 2` and
`9 * (λ / n) + 57 / (8 λ) ≤ 1 / 10`. -/
theorem ten_percent_window_arithmetic {n : ℕ} (hn : 25650 ≤ n) {lam : ℝ}
    (hlow : 285 / 2 ≤ lam) (hup : lam ≤ (n : ℝ) / 180) :
    lam / (n : ℝ) < Real.log 2 / 2 ∧
    9 * (lam / (n : ℝ)) + 57 / (8 * lam) ≤ 1 / 10 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlam_pos : 0 < lam := by linarith
  have ht_le : lam / (n : ℝ) ≤ 1 / 180 :=
    div_le_of_le_mul_pos hn_pos (by linarith)
  have ht_lt : lam / (n : ℝ) < Real.log 2 / 2 :=
    lt_of_le_of_lt ht_le one_div_180_lt_half_log_two
  have hterm2 : 57 / (8 * lam) ≤ 1 / 20 :=
    div_le_div_of_mul_le_pos (by positivity) (by norm_num) (by linarith)
  exact ⟨ht_lt, by linarith⟩

/-! ### Theorem 7.1 (`thm:relative`, Eq. `eq:relativeboundary`): Boundary limit factor -/

/-- Exact boundary limit factor `2 g(t) = (2 t / sinh(2 t))^2 ((1 - p)^2 + p^2) < 1`
for every fixed `t > 0` (Theorem 7.1, Eq. `eq:relativeboundary`). -/
theorem relative_boundary_factor_lt_one {t : ℝ} (ht : 0 < t) :
    2 * gBench t =
      (2 * t / Real.sinh (2 * t)) ^ 2 * ((1 - pOfTime t) ^ 2 + pOfTime t ^ 2) ∧
    2 * gBench t < 1 := by
  rw [gBench_eq_half_gamma_sq_h ht, ← gammaOfTime_eq_two_t_div_sinh ht]
  have h1 : 2 * (gammaOfTime t ^ 2 * hOfP (pOfTime t) / 2) =
      gammaOfTime t ^ 2 * ((1 - pOfTime t) ^ 2 + pOfTime t ^ 2) := by
    rw [hOfP_eq_sq_add_sq]; unfold sOfP; ring
  refine ⟨h1, ?_⟩
  have hγ0 := gammaOfTime_pos ht
  have hγ1 := gammaOfTime_lt_one ht
  have hp0 := pOfTime_pos ht
  have hp1 : pOfTime t < 1 / 2 := pOfTime_lt_half
  have hγ2 : gammaOfTime t ^ 2 < 1 := by nlinarith
  have hγ2_pos : 0 < gammaOfTime t ^ 2 := sq_pos_of_pos hγ0
  have hh_pos : 0 < hOfP (pOfTime t) := hOfP_pos
  have hh_lt : hOfP (pOfTime t) < 1 := by
    unfold hOfP; linarith [wOfP_pos hp0 (by linarith)]
  nlinarith

/-! ### Appendix D algebraic ingredients for the short-time loss bounds `ℓ_n, U_n` -/

/-- Coefficient `c_n = 1 + 1 / n` (Eq. `eq:finite-loss-bounds`). -/
def cConst (n : ℕ) : ℝ := 1 + 1 / (n : ℝ)

/-- Lower loss bound `ℓ_n(λ) = c_n λ e^{-λ} / (1 + λ^2 / 2)` (Eq. `eq:finite-loss-bounds`). -/
def ellLower (n : ℕ) (lam : ℝ) : ℝ :=
  cConst n * lam * Real.exp (-lam) / (1 + lam ^ 2 / 2)

/-- Upper loss bound `U_n(λ) = 1 + λ - (1 + (1 - 1/n) λ) e^{-λ}` (Eq. `eq:finite-loss-bounds`). -/
def UUpper (n : ℕ) (lam : ℝ) : ℝ :=
  1 + lam - (1 + (1 - 1 / (n : ℝ)) * lam) * Real.exp (-lam)

/-- Embedded two-step return probability `r_i = (2 i (n - i) + n) / n^2` given `N_0 = i`
(Appendix D, `finite_certificate_proofs.tex`). -/
def twoStepReturnProb (n i : ℕ) : ℝ :=
  (2 * (i : ℝ) * ((n : ℝ) - (i : ℝ)) + (n : ℝ)) / (n : ℝ) ^ 2

lemma twoStepReturnProb_bounds {n i : ℕ} (hn : 1 ≤ n) (hi : i ≤ n) :
    0 ≤ twoStepReturnProb n i ∧ twoStepReturnProb n i ≤ 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hi_nn : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  have hi_le : (i : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hi
  unfold twoStepReturnProb
  constructor
  · apply div_nonneg _ (sq_nonneg _)
    nlinarith
  · apply div_le_of_le_mul_pos (sq_pos_of_pos hn_pos)
    by_cases hn2 : 2 ≤ n
    · have hn2' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      have hsq : 2 * (i : ℝ) * ((n : ℝ) - (i : ℝ)) ≤ (n : ℝ) ^ 2 / 2 := by
        have : (n : ℝ) ^ 2 / 2 - 2 * (i : ℝ) * ((n : ℝ) - (i : ℝ)) =
            2 * ((i : ℝ) - (n : ℝ) / 2) ^ 2 := by ring
        nlinarith [sq_nonneg ((i : ℝ) - (n : ℝ) / 2)]
      nlinarith
    · have hn1 : n = 1 := by omega
      subst hn1
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl <;> norm_num

/-- Two-mass risk lower bound (Appendix D, `finite_certificate_proofs.tex`):
for `0 ≤ r_i ≤ 1`, retaining zero-jump and two-jump return weights `w_0 = e^{-λ}`,
`w_2 = e^{-λ} λ^2 r_i / 2` gives minimum risk `≥ 2 λ^2 e^{-λ} r_i / (1 + λ^2 / 2)`. -/
lemma two_mass_return_risk_lower {lam ri : ℝ} (hri0 : 0 ≤ ri) (hri1 : ri ≤ 1) :
    let w0 := Real.exp (-lam)
    let w2 := Real.exp (-lam) * lam ^ 2 * ri / 2
    2 * lam ^ 2 * Real.exp (-lam) * ri / (1 + lam ^ 2 / 2) ≤
      4 * w0 * w2 / (w0 + w2) := by
  intro w0 w2
  have hexp : 0 < Real.exp (-lam) := Real.exp_pos _
  have hden1 : 0 < 1 + lam ^ 2 / 2 := by positivity
  have hden2 : 0 < 1 + lam ^ 2 * ri / 2 := by nlinarith [sq_nonneg lam]
  have hw_pos : 0 < w0 + w2 := by
    have : w0 + w2 = Real.exp (-lam) * (1 + lam ^ 2 * ri / 2) := by dsimp [w0, w2]; ring
    rw [this]; exact mul_pos hexp hden2
  have hsimp : 4 * w0 * w2 / (w0 + w2) =
      2 * lam ^ 2 * Real.exp (-lam) * ri / (1 + lam ^ 2 * ri / 2) := by
    dsimp [w0, w2]
    have hd2 : 1 + lam ^ 2 * ri / 2 ≠ 0 := ne_of_gt hden2
    have hsum0 : Real.exp (-lam) + Real.exp (-lam) * lam ^ 2 * ri / 2 ≠ 0 := ne_of_gt hw_pos
    field_simp
    ring
  rw [hsimp]
  apply div_le_div_of_mul_le_pos hden1 hden2
  have hnum_nn : 0 ≤ 2 * lam ^ 2 * Real.exp (-lam) * ri := by positivity
  have hle : 1 + lam ^ 2 * ri / 2 ≤ 1 + lam ^ 2 / 2 := by nlinarith [sq_nonneg lam]
  nlinarith

/-- Stationary average of the embedded two-step return probability (Appendix D,
Eq. `eq:finite-return`): `𝔼_{π_n}[r_i] = c_n / 2 = (1 + 1 / n) / 2`. -/
theorem twoStepReturnProb_stationary_avg {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ Finset.range (n + 1), ehrenfestPi n i * twoStepReturnProb n i = cConst n / 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have h20 : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hexp : ∀ i ∈ Finset.range (n + 1),
      ehrenfestPi n i * twoStepReturnProb n i =
        (2 / ((2 : ℝ) ^ n * (n : ℝ) ^ 2)) *
          ((n.choose i : ℝ) * (i : ℝ) * ((n : ℝ) - (i : ℝ))) +
        ((n : ℝ) / ((2 : ℝ) ^ n * (n : ℝ) ^ 2)) * (n.choose i : ℝ) := by
    intro i _
    unfold ehrenfestPi twoStepReturnProb
    ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hs1 := sum_choose_real n
  have hs2 := sum_choose_mul_compl n
  have hs2' : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (i : ℝ) * ((n : ℝ) - (i : ℝ)) =
      (n : ℝ) * ((n : ℝ) - 1) * (2 : ℝ) ^ n / 4 := by linarith
  rw [hs1, hs2']
  unfold cConst
  field_simp
  ring

end SampledClock

end
