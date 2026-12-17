import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import SampledClock.Basic

/-!
# The Stationary Symmetric Ehrenfest Endpoint Experiment

Formalization of Section 4 (`sec_ehr_protocol.tex`), the exact particle-configuration
representation, Proposition 4.1 (`prop:exact`), the backward Kolmogorov equation,
and the posterior parity / residual control identities from Appendices D–F:
- Parameter functions `pOfTime`, `sOfP`, `rOfP`, `wOfP`, `hOfP`, `nuOfNP`, `dOfNP`,
  `eOfNP`, `gammaOfTime`, `H0`, `Bn`, `gBench` and their algebraic identities
  (including Eq. `eq:finite-gaussian-identity`).
- Exact independent-particle configuration space `Config n := Fin n → Bool × Bool`.
- Exact combinatorial equivalence `cellMass_eq_pi_mul_kernel` with the binomial
  transition kernel `ehrenfestKernel` (Eq. `eq:transition`).
- Exact time derivative `hasDerivAt_cellMass_time` and backward Kolmogorov equation
  `hasDerivAt_ehrenfestKernel_backward`.
- Exact retained information fraction `ehrenfestRetained` (`R_n(nt)`) and the
  latent-score identity `ehrenfest_score_identity` (Eq. `eq:residual-latent-score`).
- Combinatorial-involution proof of the posterior recurrence `posterior_recurrence`
  (Eq. `eq:gaussian-control-identity`) for arbitrary `f : ℝ → ℝ`, yielding both the
  parity identity `parity_cell_identity` (Eq. `eq:residual-parity-identity`) and
  the residual control identity `residual_control_cell_identity`
  (Eq. `eq:residual-differentiated-identity`) without higher likelihood derivatives.

Author: Samuil Petkov.
-/

noncomputable section

namespace SampledClock

open scoped Classical


/-! ### Scalar parameters and benchmark functions -/

/-- Single-particle odd-flip probability `p(t) = (1 - e^{-2t}) / 2`. -/
def pOfTime (t : ℝ) : ℝ := (1 - Real.exp (-2 * t)) / 2

/-- No-flip probability `s = 1 - p`. -/
def sOfP (p : ℝ) : ℝ := 1 - p

/-- Correlation `r = 1 - 2p = e^{-2t}`. -/
def rOfP (p : ℝ) : ℝ := 1 - 2 * p

/-- Single-particle flip variance `w = p(1 - p)`. -/
def wOfP (p : ℝ) : ℝ := p * (1 - p)

/-- `h = p^2 + (1 - p)^2 = 1 - 2w`. -/
def hOfP (p : ℝ) : ℝ := 1 - 2 * wOfP p

/-- `ν = n w`. -/
def nuOfNP (n : ℕ) (p : ℝ) : ℝ := (n : ℝ) * wOfP p

/-- Quadratic-projection denominator `d = 2ν + r^2 = 1 + 2(n - 2)w`. -/
def dOfNP (n : ℕ) (p : ℝ) : ℝ := 2 * nuOfNP n p + rOfP p ^ 2

/-- Residual-certificate denominator `e = 2ν + 3 - 14w`. -/
def eOfNP (n : ℕ) (p : ℝ) : ℝ := 2 * nuOfNP n p + 3 - 14 * wOfP p

/-- Score-conversion factor `γ = t r / w = 2t / sinh(2t)`. -/
def gammaOfTime (t : ℝ) : ℝ :=
  t * rOfP (pOfTime t) / wOfP (pOfTime t)

/-- Labelled-particle upper bound `H_0(t) = 4t / (e^{4t} - 1)` (Eq. `eq:finite-endpoint-bounds`). -/
def H0 (t : ℝ) : ℝ :=
  4 * t / (Real.exp (4 * t) - 1)

/-- Quadratic lower bound `B_n(t)` (Eq. `eq:finite-endpoint-bounds`). -/
def Bn (n : ℕ) (t : ℝ) : ℝ :=
  4 * t * (Real.exp (4 * t) + 1) /
    ((Real.exp (4 * t) - 1) * ((n : ℝ) * (Real.exp (4 * t) - 1) + 2))

/-- Matched Gaussian log-clock information `g(t)` (Eq. `eq:g`). -/
def gBench (t : ℝ) : ℝ :=
  4 * t ^ 2 * (Real.exp (-4 * t) * (1 + Real.exp (-4 * t))) / (1 - Real.exp (-4 * t)) ^ 2

lemma rOfP_sq_eq (p : ℝ) : rOfP p ^ 2 = 1 - 4 * wOfP p := by
  unfold rOfP wOfP; ring

lemma hOfP_eq_sq_add_sq (p : ℝ) : hOfP p = sOfP p ^ 2 + p ^ 2 := by
  unfold hOfP sOfP wOfP; ring

lemma hOfP_eq_half_one_add_r_sq (p : ℝ) : hOfP p = (1 + rOfP p ^ 2) / 2 := by
  unfold hOfP rOfP wOfP; ring

lemma dOfNP_eq_one_add (n : ℕ) (p : ℝ) :
    dOfNP n p = 1 + 2 * ((n : ℝ) - 2) * wOfP p := by
  unfold dOfNP nuOfNP rOfP wOfP; ring

lemma rOfP_pOfTime (t : ℝ) : rOfP (pOfTime t) = Real.exp (-2 * t) := by
  unfold rOfP pOfTime; ring

lemma pOfTime_pos {t : ℝ} (ht : 0 < t) : 0 < pOfTime t := by
  unfold pOfTime
  have h1 : Real.exp (-2 * t) < 1 := exp_neg_two_lt_one ht
  linarith

lemma pOfTime_lt_half {t : ℝ} : pOfTime t < 1 / 2 := by
  unfold pOfTime
  have h1 : 0 < Real.exp (-2 * t) := Real.exp_pos _
  linarith

lemma sOfP_pos {p : ℝ} (hp1 : p < 1) : 0 < sOfP p := by
  unfold sOfP; linarith

lemma rOfP_pos {p : ℝ} (hp : p < 1 / 2) : 0 < rOfP p := by
  unfold rOfP; linarith

lemma wOfP_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < wOfP p := by
  unfold wOfP; nlinarith

lemma wOfP_lt_quarter {p : ℝ} (hp : p < 1 / 2) : wOfP p < 1 / 4 := by
  unfold wOfP
  have hsq : 0 < (1 / 2 - p) ^ 2 := sq_pos_of_pos (by linarith)
  nlinarith

lemma hOfP_pos {p : ℝ} : 0 < hOfP p := by
  rw [hOfP_eq_half_one_add_r_sq]
  have := sq_nonneg (rOfP p)
  linarith

lemma dOfNP_pos {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    0 < dOfNP n p := by
  unfold dOfNP nuOfNP
  have hw := wOfP_pos hp0 (by linarith)
  have hr := rOfP_pos hp1
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  nlinarith [sq_pos_of_pos hr]

lemma exp_neg_four_eq_r_sq (t : ℝ) :
    Real.exp (-4 * t) = rOfP (pOfTime t) ^ 2 := by
  rw [rOfP_pOfTime, sq, ← Real.exp_add]
  congr 1; ring

lemma exp_four_eq_inv_r_sq (t : ℝ) :
    Real.exp (4 * t) = (rOfP (pOfTime t) ^ 2)⁻¹ := by
  rw [← exp_neg_four_eq_r_sq, ← Real.exp_neg]
  congr 1; ring

lemma wOfP_pOfTime (t : ℝ) :
    wOfP (pOfTime t) = (1 - Real.exp (-4 * t)) / 4 := by
  have h := rOfP_sq_eq (pOfTime t)
  rw [← exp_neg_four_eq_r_sq] at h
  linarith

lemma gammaOfTime_eq_two_t_div_sinh {t : ℝ} (ht : 0 < t) :
    gammaOfTime t = 2 * t / Real.sinh (2 * t) := by
  unfold gammaOfTime
  rw [rOfP_pOfTime, wOfP_pOfTime, Real.sinh_eq]
  have he_pos : 0 < Real.exp (2 * t) := Real.exp_pos _
  have he_neg_eq : Real.exp (-2 * t) = (Real.exp (2 * t))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  have he4_eq : Real.exp (-4 * t) = (Real.exp (2 * t))⁻¹ ^ 2 := by
    rw [← he_neg_eq, sq, ← Real.exp_add]; congr 1; ring
  have h1 : 1 < Real.exp (2 * t) := Real.one_lt_exp_iff.mpr (by linarith)
  have hlt1 : Real.exp (-(2 * t)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hden1 : 1 - Real.exp (-4 * t) ≠ 0 := by
    have : Real.exp (-4 * t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hneg2 : Real.exp (-(2 * t)) = (Real.exp (2 * t))⁻¹ := Real.exp_neg (2 * t)
  rw [hneg2, he4_eq, he_neg_eq]
  have he0 : Real.exp (2 * t) ≠ 0 := ne_of_gt he_pos
  have hden1' : 1 - (Real.exp (2 * t))⁻¹ ^ 2 ≠ 0 := by rwa [← he4_eq]
  have hden2' : Real.exp (2 * t) - (Real.exp (2 * t))⁻¹ ≠ 0 := by
    rw [← hneg2]; linarith
  field_simp
  ring

lemma gammaOfTime_pos {t : ℝ} (ht : 0 < t) : 0 < gammaOfTime t := by
  unfold gammaOfTime
  have hp0 := pOfTime_pos ht
  have hp1 : pOfTime t < 1 / 2 := pOfTime_lt_half
  have hr := rOfP_pos hp1
  have hw := wOfP_pos hp0 (by linarith)
  exact div_pos (mul_pos ht hr) hw

lemma gammaOfTime_lt_one {t : ℝ} (ht : 0 < t) : gammaOfTime t < 1 := by
  rw [gammaOfTime_eq_two_t_div_sinh ht]
  exact two_mul_div_sinh_lt_one ht

lemma rOfP_le_gammaOfTime {t : ℝ} (ht : 0 < t) :
    rOfP (pOfTime t) ≤ gammaOfTime t := by
  unfold gammaOfTime
  rw [wOfP_pOfTime]
  have h1 : 1 - Real.exp (-4 * t) ≤ 4 * t := by
    have h := one_sub_exp_neg_le (4 * t)
    rwa [show -(4 * t) = -4 * t by ring] at h
  have hden : 0 < (1 - Real.exp (-4 * t)) / 4 := by
    have : Real.exp (-4 * t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hr : 0 < rOfP (pOfTime t) := rOfP_pos pOfTime_lt_half
  apply le_div_of_mul_le_pos hden
  nlinarith

lemma gBench_eq_half_gamma_sq_h {t : ℝ} (ht : 0 < t) :
    gBench t = gammaOfTime t ^ 2 * hOfP (pOfTime t) / 2 := by
  unfold gBench gammaOfTime
  rw [hOfP_eq_half_one_add_r_sq, ← exp_neg_four_eq_r_sq, wOfP_pOfTime]
  have hden : 1 - Real.exp (-4 * t) ≠ 0 := by
    have : Real.exp (-4 * t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hr2 : rOfP (pOfTime t) ^ 2 = Real.exp (-4 * t) := (exp_neg_four_eq_r_sq t).symm
  field_simp
  rw [hr2]
  ring

lemma gBench_pos {t : ℝ} (ht : 0 < t) : 0 < gBench t := by
  rw [gBench_eq_half_gamma_sq_h ht]
  have h1 := gammaOfTime_pos ht
  have h2 := hOfP_pos (p := pOfTime t)
  positivity

lemma H0_eq_gamma_sq_w {t : ℝ} (ht : 0 < t) :
    t * H0 t = gammaOfTime t ^ 2 * wOfP (pOfTime t) := by
  unfold H0 gammaOfTime
  have he4_pos : 0 < Real.exp (4 * t) := Real.exp_pos _
  have he4_sub : Real.exp (4 * t) - 1 ≠ 0 := ne_of_gt (exp_four_sub_one_pos ht)
  have hw_pos : 0 < wOfP (pOfTime t) := wOfP_pos (pOfTime_pos ht) (by linarith [pOfTime_lt_half (t := t)])
  have hw0 : wOfP (pOfTime t) ≠ 0 := ne_of_gt hw_pos
  have hr2 : rOfP (pOfTime t) ^ 2 = (Real.exp (4 * t))⁻¹ := by
    rw [← exp_neg_four_eq_r_sq, ← Real.exp_neg]; congr 1; ring
  have hw_exp : wOfP (pOfTime t) = (1 - (Real.exp (4 * t))⁻¹) / 4 := by
    rw [wOfP_pOfTime, ← Real.exp_neg]; congr 3; ring
  have he0 : Real.exp (4 * t) ≠ 0 := ne_of_gt he4_pos
  have hrew : (t * rOfP (pOfTime t) / wOfP (pOfTime t)) ^ 2 * wOfP (pOfTime t) =
      t ^ 2 * rOfP (pOfTime t) ^ 2 / wOfP (pOfTime t) := by
    field_simp
  rw [hrew, hr2, hw_exp]
  have hsub' : 1 - (Real.exp (4 * t))⁻¹ ≠ 0 := by
    have : (Real.exp (4 * t))⁻¹ < 1 := by
      rw [← Real.exp_neg]; exact Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  field_simp

/-- Exact quadratic-reference identity `n t B_n(t) = γ^2 ν h / d`. -/
lemma Bn_eq_gamma_sq {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    (n : ℝ) * t * Bn n t =
      gammaOfTime t ^ 2 * nuOfNP n (pOfTime t) * hOfP (pOfTime t) / dOfNP n (pOfTime t) := by
  unfold Bn gammaOfTime dOfNP nuOfNP
  have hp0 := pOfTime_pos ht
  have hp1 : pOfTime t < 1 / 2 := pOfTime_lt_half
  have hw_pos : 0 < wOfP (pOfTime t) := wOfP_pos hp0 (by linarith)
  have hd_pos : 0 < 2 * ((n : ℝ) * wOfP (pOfTime t)) + rOfP (pOfTime t) ^ 2 :=
    dOfNP_pos hn hp0 hp1
  have he4_pos : 0 < Real.exp (4 * t) := Real.exp_pos _
  have he4_sub : 0 < Real.exp (4 * t) - 1 := exp_four_sub_one_pos ht
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden2 : 0 < (n : ℝ) * (Real.exp (4 * t) - 1) + 2 := by positivity
  have hr2 : rOfP (pOfTime t) ^ 2 = 1 / Real.exp (4 * t) := by
    rw [one_div, ← exp_neg_four_eq_r_sq, ← Real.exp_neg]; congr 1; ring
  have hw_exp : wOfP (pOfTime t) = (Real.exp (4 * t) - 1) / (4 * Real.exp (4 * t)) := by
    rw [wOfP_pOfTime]
    have hneg : Real.exp (-4 * t) = 1 / Real.exp (4 * t) := by
      rw [one_div, ← Real.exp_neg]; congr 1; ring
    have he0 : Real.exp (4 * t) ≠ 0 := ne_of_gt he4_pos
    rw [hneg]; field_simp
  have hh_exp : hOfP (pOfTime t) = (Real.exp (4 * t) + 1) / (2 * Real.exp (4 * t)) := by
    have he0 : Real.exp (4 * t) ≠ 0 := ne_of_gt he4_pos
    rw [hOfP_eq_half_one_add_r_sq, hr2]; field_simp
  have hw0 : wOfP (pOfTime t) ≠ 0 := ne_of_gt hw_pos
  have hd0 : 2 * ((n : ℝ) * wOfP (pOfTime t)) + rOfP (pOfTime t) ^ 2 ≠ 0 := ne_of_gt hd_pos
  have he0 : Real.exp (4 * t) ≠ 0 := ne_of_gt he4_pos
  have hesub0 : Real.exp (4 * t) - 1 ≠ 0 := ne_of_gt he4_sub
  have hden20 : (n : ℝ) * (Real.exp (4 * t) - 1) + 2 ≠ 0 := ne_of_gt hden2
  have hstep :
      (t * rOfP (pOfTime t) / wOfP (pOfTime t)) ^ 2 * ((n : ℝ) * wOfP (pOfTime t)) *
          hOfP (pOfTime t) / (2 * ((n : ℝ) * wOfP (pOfTime t)) + rOfP (pOfTime t) ^ 2) =
      (n : ℝ) * t ^ 2 * rOfP (pOfTime t) ^ 2 * hOfP (pOfTime t) /
        (wOfP (pOfTime t) * (2 * ((n : ℝ) * wOfP (pOfTime t)) + rOfP (pOfTime t) ^ 2)) := by
    field_simp
  rw [hstep, hr2, hw_exp, hh_exp]
  have hdd' : 2 * ((n : ℝ) * ((Real.exp (4 * t) - 1) / (4 * Real.exp (4 * t)))) +
      1 / Real.exp (4 * t) = ((n : ℝ) * (Real.exp (4 * t) - 1) + 2) / (2 * Real.exp (4 * t)) := by
    field_simp
    try ring
  rw [hdd']
  field_simp
  try ring

/-- Equation `eq:finite-gaussian-identity`:
`n t B_n(t) = g(t) * (n (e^{4t} - 1)) / (n (e^{4t} - 1) + 2)`. -/
theorem Bn_eq_gBench_mul_ratio {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    (n : ℝ) * t * Bn n t =
      gBench t * ((n : ℝ) * (Real.exp (4 * t) - 1)) /
        ((n : ℝ) * (Real.exp (4 * t) - 1) + 2) := by
  unfold Bn gBench
  have he4_pos : 0 < Real.exp (4 * t) := Real.exp_pos _
  have he4_sub : 0 < Real.exp (4 * t) - 1 := exp_four_sub_one_pos ht
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden2 : 0 < (n : ℝ) * (Real.exp (4 * t) - 1) + 2 := by positivity
  have heneg : Real.exp (-4 * t) = (Real.exp (4 * t))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  have hsub_neg : 1 - Real.exp (-4 * t) ≠ 0 := by
    have : Real.exp (-4 * t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have he0 : Real.exp (4 * t) ≠ 0 := ne_of_gt he4_pos
  have hesub0 : Real.exp (4 * t) - 1 ≠ 0 := ne_of_gt he4_sub
  have hden20 : (n : ℝ) * (Real.exp (4 * t) - 1) + 2 ≠ 0 := ne_of_gt hden2
  rw [heneg]
  have hsub_inv : 1 - (Real.exp (4 * t))⁻¹ ≠ 0 := by rwa [← heneg]
  field_simp

lemma Bn_pos {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) : 0 < Bn n t := by
  unfold Bn
  have he4_pos : 0 < Real.exp (4 * t) := Real.exp_pos _
  have he4_sub : 0 < Real.exp (4 * t) - 1 := exp_four_sub_one_pos ht
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  positivity

/-! ### Exact independent-particle configuration space -/

/-- Endpoint configuration of `n` independent particles: `(x₀ k, x₁ k) ∈ Bool × Bool`. -/
abbrev Config (n : ℕ) := Fin n → Bool × Bool

/-- Stationary single-particle transition mass: `(1 - p)/2` if unchanged, `p/2` if flipped. -/
def particleWeight (p : ℝ) (c : Bool × Bool) : ℝ :=
  if c.1 = c.2 then (1 - p) / 2 else p / 2

/-- Joint stationary weight of an `n`-particle configuration. -/
def configWeight (n : ℕ) (p : ℝ) (ω : Config n) : ℝ :=
  ∏ k : Fin n, particleWeight p (ω k)

/-- Expectation under the stationary `n`-particle endpoint distribution. -/
def configExp (n : ℕ) (p : ℝ) (F : Config n → ℝ) : ℝ :=
  ∑ ω : Config n, configWeight n p ω * F ω

/-- Particle counts in each of the four `(initial, final)` states:
`k1` (`0→0`), `k2` (`1→1`), `k3` (`0→1`), `k4` (`1→0`). -/
def k1 {n : ℕ} (ω : Config n) : ℕ :=
  (Finset.univ.filter fun k : Fin n => ω k = (false, false)).card

def k2 {n : ℕ} (ω : Config n) : ℕ :=
  (Finset.univ.filter fun k : Fin n => ω k = (true, true)).card

def k3 {n : ℕ} (ω : Config n) : ℕ :=
  (Finset.univ.filter fun k : Fin n => ω k = (false, true)).card

def k4 {n : ℕ} (ω : Config n) : ℕ :=
  (Finset.univ.filter fun k : Fin n => ω k = (true, false)).card

/-- Initial aggregate count `N_0`. -/
def N0 {n : ℕ} (ω : Config n) : ℕ :=
  (Finset.univ.filter fun k : Fin n => (ω k).1 = true).card

/-- Terminal aggregate count `N_Δ`. -/
def N1 {n : ℕ} (ω : Config n) : ℕ :=
  (Finset.univ.filter fun k : Fin n => (ω k).2 = true).card

/-- Parity-change count `M` (number of particles with different initial and final states). -/
def MCount {n : ℕ} (ω : Config n) : ℕ :=
  (Finset.univ.filter fun k : Fin n => (ω k).1 ≠ (ω k).2).card

lemma N0_eq_k2_add_k4 {n : ℕ} (ω : Config n) : N0 ω = k2 ω + k4 ω := by
  unfold N0 k2 k4
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    rcases ω k with ⟨a, b⟩; cases a <;> cases b <;> simp
  · rw [Finset.disjoint_left]; intro k h1 h2
    simp only [Finset.mem_filter] at h1 h2
    rw [h1.2] at h2; simp at h2

lemma N1_eq_k2_add_k3 {n : ℕ} (ω : Config n) : N1 ω = k2 ω + k3 ω := by
  unfold N1 k2 k3
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    rcases ω k with ⟨a, b⟩; cases a <;> cases b <;> simp
  · rw [Finset.disjoint_left]; intro k h1 h2
    simp only [Finset.mem_filter] at h1 h2
    rw [h1.2] at h2; simp at h2

lemma MCount_eq_k3_add_k4 {n : ℕ} (ω : Config n) : MCount ω = k3 ω + k4 ω := by
  unfold MCount k3 k4
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    rcases ω k with ⟨a, b⟩; cases a <;> cases b <;> simp
  · rw [Finset.disjoint_left]; intro k h1 h2
    simp only [Finset.mem_filter] at h1 h2
    rw [h1.2] at h2; simp at h2

lemma k1_add_k2_eq_sub_MCount {n : ℕ} (ω : Config n) :
    k1 ω + k2 ω + MCount ω = n := by
  rw [MCount_eq_k3_add_k4]
  have h12 : k1 ω + k2 ω = (Finset.univ.filter fun k : Fin n => (ω k).1 = (ω k).2).card := by
    unfold k1 k2
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      rcases ω k with ⟨a, b⟩; cases a <;> cases b <;> simp
    · rw [Finset.disjoint_left]; intro k h1 h2
      simp only [Finset.mem_filter] at h1 h2; rw [h1.2] at h2; simp at h2
  rw [h12, ← MCount_eq_k3_add_k4]
  unfold MCount
  rw [← Finset.card_union_of_disjoint]
  · have huniv : (Finset.univ.filter fun k : Fin n => (ω k).1 = (ω k).2) ∪
        (Finset.univ.filter fun k : Fin n => (ω k).1 ≠ (ω k).2) = Finset.univ := by
      ext k; simp [em]
    rw [huniv, Finset.card_univ, Fintype.card_fin]
  · rw [Finset.disjoint_left]; intro k h1 h2
    simp only [Finset.mem_filter] at h1 h2; exact h2.2 h1.2

lemma N0_le {n : ℕ} (ω : Config n) : N0 ω ≤ n := by
  unfold N0
  calc (Finset.univ.filter fun k : Fin n => (ω k).1 = true).card
      ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := by simp

lemma N1_le {n : ℕ} (ω : Config n) : N1 ω ≤ n := by
  unfold N1
  calc (Finset.univ.filter fun k : Fin n => (ω k).2 = true).card
      ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := by simp

lemma MCount_le {n : ℕ} (ω : Config n) : MCount ω ≤ n := by
  have := k1_add_k2_eq_sub_MCount ω; omega

lemma configWeight_pos {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ω : Config n) :
    0 < configWeight n p ω := by
  unfold configWeight
  apply Finset.prod_pos
  intro k _
  unfold particleWeight
  split_ifs <;> linarith

lemma configWeight_eq_pow {n : ℕ} (p : ℝ) (ω : Config n) :
    configWeight n p ω =
      ((1 : ℝ) / (2 : ℝ) ^ n) * p ^ MCount ω * (1 - p) ^ (n - MCount ω) := by
  unfold configWeight
  let S := Finset.univ.filter fun k : Fin n => (ω k).1 ≠ (ω k).2
  have hS : S.card = MCount ω := rfl
  have hSc : Sᶜ.card = n - MCount ω := by
    rw [Finset.card_compl, Fintype.card_fin, hS]
  have hsplit : ∏ k : Fin n, particleWeight p (ω k) =
      (∏ k ∈ S, particleWeight p (ω k)) * (∏ k ∈ Sᶜ, particleWeight p (ω k)) := by
    have hunion : S ∪ Sᶜ = Finset.univ := by ext k; simp
    rw [← Finset.prod_union disjoint_compl_right, hunion]
  have h1 : ∏ k ∈ S, particleWeight p (ω k) = (p / 2) ^ MCount ω := by
    rw [← hS, ← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro k hk
    have hne : (ω k).1 ≠ (ω k).2 := (Finset.mem_filter.mp hk).2
    unfold particleWeight; rw [if_neg hne]
  have h2 : ∏ k ∈ Sᶜ, particleWeight p (ω k) = ((1 - p) / 2) ^ (n - MCount ω) := by
    rw [← hSc, ← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro k hk
    have hnot : ¬ (ω k).1 ≠ (ω k).2 := by
      have := Finset.mem_compl.mp hk
      intro hc; exact this (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hc⟩)
    have heq : (ω k).1 = (ω k).2 := not_not.mp hnot
    unfold particleWeight; rw [if_pos heq]
  rw [hsplit, h1, h2, div_pow, div_pow]
  have h2pow : (2 : ℝ) ^ MCount ω * (2 : ℝ) ^ (n - MCount ω) = (2 : ℝ) ^ n := by
    rw [← pow_add, Nat.add_sub_of_le (MCount_le ω)]
  have h2a : (2 : ℝ) ^ MCount ω ≠ 0 := by positivity
  have h2b : (2 : ℝ) ^ (n - MCount ω) ≠ 0 := by positivity
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [← h2pow]
  field_simp

/-! ### Endpoint statistics, Krawtchouk polynomials, and control variates -/

/-- Axial sum `A = N_0 + N_Δ - n = k_2 - k_1`. -/
def AVal {n : ℕ} (ω : Config n) : ℝ := (N0 ω : ℝ) + (N1 ω : ℝ) - (n : ℝ)

/-- Axial difference `D = N_Δ - N_0 = k_3 - k_4`. -/
def DVal {n : ℕ} (ω : Config n) : ℝ := (N1 ω : ℝ) - (N0 ω : ℝ)

/-- Centered flip count `X = M - n p`. -/
def XVal {n : ℕ} (p : ℝ) (ω : Config n) : ℝ := (MCount ω : ℝ) - (n : ℝ) * p

/-- Second binomial Krawtchouk polynomial `H_2 = X^2 - r X - ν` (Eq. `eq:residual-polynomials`). -/
def H2Val {n : ℕ} (p : ℝ) (ω : Config n) : ℝ :=
  XVal p ω ^ 2 - rOfP p * XVal p ω - nuOfNP n p

/-- Third binomial Krawtchouk polynomial `H_3` (Eq. `eq:residual-polynomials`). -/
def H3Val {n : ℕ} (p : ℝ) (ω : Config n) : ℝ :=
  XVal p ω ^ 3 - 3 * rOfP p * XVal p ω ^ 2 +
    (2 * rOfP p ^ 2 - (3 * (n : ℝ) - 2) * wOfP p) * XVal p ω +
    2 * nuOfNP n p * rOfP p

/-- Centered quadratic endpoint statistics `W_1 = A^2 - n(1 - p)` and `W_2 = D^2 - np`. -/
def W1Val {n : ℕ} (p : ℝ) (ω : Config n) : ℝ := AVal ω ^ 2 - (n : ℝ) * sOfP p
def W2Val {n : ℕ} (p : ℝ) (ω : Config n) : ℝ := DVal ω ^ 2 - (n : ℝ) * p

/-- Projected quadratic score statistic `L = s^2 W_2 - p^2 W_1`. -/
def LVal {n : ℕ} (p : ℝ) (ω : Config n) : ℝ :=
  sOfP p ^ 2 * W2Val p ω - p ^ 2 * W1Val p ω

/-- Posterior-recurrence weight `α = p^2 ((n - M)^2 - A^2)`. -/
def alphaVal {n : ℕ} (p : ℝ) (ω : Config n) : ℝ :=
  p ^ 2 * (((n : ℝ) - (MCount ω : ℝ)) ^ 2 - AVal ω ^ 2)

/-- Posterior-recurrence weight `β = s^2 (M^2 - D^2)`. -/
def betaVal {n : ℕ} (p : ℝ) (ω : Config n) : ℝ :=
  sOfP p ^ 2 * ((MCount ω : ℝ) ^ 2 - DVal ω ^ 2)

/-- Conditional-mean-zero control variate `T_f = α f(M + 2) - β f(M)`
(Appendix F, Eq. `eq:gaussian-controls`). -/
def TfVal {n : ℕ} (p : ℝ) (f : ℝ → ℝ) (ω : Config n) : ℝ :=
  alphaVal p ω * f ((MCount ω : ℝ) + 2) - betaVal p ω * f (MCount ω)

def T0Val {n : ℕ} (p : ℝ) (ω : Config n) : ℝ := TfVal p (fun _ => 1) ω

def T1Val {n : ℕ} (p : ℝ) (ω : Config n) : ℝ :=
  TfVal p (fun m => (m - (n : ℝ) * p) - 1) ω

def T2Val {n : ℕ} (p : ℝ) (ω : Config n) : ℝ :=
  TfVal p (fun m =>
    ((m - (n : ℝ) * p) ^ 2 - rOfP p * (m - (n : ℝ) * p) - nuOfNP n p) -
      2 * (m - (n : ℝ) * p) + 2 + rOfP p) ω

/-- Derivative `L' = -2 s D^2 - 2 p A^2 - n (r^2 - 2 w)` (Eq. `eq:residual-differentiated-identity`). -/
def LPrimeVal {n : ℕ} (p : ℝ) (ω : Config n) : ℝ :=
  -2 * sOfP p * DVal ω ^ 2 - 2 * p * AVal ω ^ 2 - (n : ℝ) * (rOfP p ^ 2 - 2 * wOfP p)

/-- Coefficient `β = (d w)' = r (1 + 4 (n - 2) w)`. -/
def betaDW (n : ℕ) (p : ℝ) : ℝ := rOfP p * (1 + 4 * ((n : ℝ) - 2) * wOfP p)

/-- Latent residual polynomial `Z = (L - β) X + w L' - r H_3` (Appendix E). -/
def ZVal {n : ℕ} (p : ℝ) (ω : Config n) : ℝ :=
  (LVal p ω - betaDW n p) * XVal p ω + wOfP p * LPrimeVal p ω - rOfP p * H3Val p ω

lemma AVal_eq_k2_sub_k1 {n : ℕ} (ω : Config n) :
    AVal ω = (k2 ω : ℝ) - (k1 ω : ℝ) := by
  unfold AVal
  have h1 := N0_eq_k2_add_k4 ω
  have h2 := N1_eq_k2_add_k3 ω
  have h3 := k1_add_k2_eq_sub_MCount ω
  have h4 := MCount_eq_k3_add_k4 ω
  have hc1 : (N0 ω : ℝ) = (k2 ω : ℝ) + (k4 ω : ℝ) := by exact_mod_cast h1
  have hc2 : (N1 ω : ℝ) = (k2 ω : ℝ) + (k3 ω : ℝ) := by exact_mod_cast h2
  have hc3 : (k1 ω : ℝ) + (k2 ω : ℝ) + ((k3 ω : ℝ) + (k4 ω : ℝ)) = (n : ℝ) := by
    have : k1 ω + k2 ω + (k3 ω + k4 ω) = n := by omega
    exact_mod_cast this
  linarith

lemma DVal_eq_k3_sub_k4 {n : ℕ} (ω : Config n) :
    DVal ω = (k3 ω : ℝ) - (k4 ω : ℝ) := by
  unfold DVal
  have hc1 : (N0 ω : ℝ) = (k2 ω : ℝ) + (k4 ω : ℝ) := by exact_mod_cast N0_eq_k2_add_k4 ω
  have hc2 : (N1 ω : ℝ) = (k2 ω : ℝ) + (k3 ω : ℝ) := by exact_mod_cast N1_eq_k2_add_k3 ω
  linarith

lemma alphaVal_eq_four_k1_k2 {n : ℕ} (p : ℝ) (ω : Config n) :
    alphaVal p ω = 4 * (k1 ω : ℝ) * (k2 ω : ℝ) * p ^ 2 := by
  unfold alphaVal
  rw [AVal_eq_k2_sub_k1 ω]
  have h1 : (n : ℝ) - (MCount ω : ℝ) = (k1 ω : ℝ) + (k2 ω : ℝ) := by
    have hc : (k1 ω : ℝ) + (k2 ω : ℝ) + (MCount ω : ℝ) = (n : ℝ) := by
      exact_mod_cast k1_add_k2_eq_sub_MCount ω
    linarith
  rw [h1]
  ring

lemma betaVal_eq_four_k3_k4 {n : ℕ} (p : ℝ) (ω : Config n) :
    betaVal p ω = 4 * (k3 ω : ℝ) * (k4 ω : ℝ) * sOfP p ^ 2 := by
  unfold betaVal
  rw [DVal_eq_k3_sub_k4 ω]
  have h1 : (MCount ω : ℝ) = (k3 ω : ℝ) + (k4 ω : ℝ) := by
    exact_mod_cast MCount_eq_k3_add_k4 ω
  rw [h1]
  ring

/-- Exact polynomial identity `T_0 = L - d X - r H_2` (Appendix F). -/
lemma T0Val_eq_L_sub {n : ℕ} (p : ℝ) (ω : Config n) :
    T0Val p ω = LVal p ω - dOfNP n p * XVal p ω - rOfP p * H2Val p ω := by
  unfold T0Val TfVal alphaVal betaVal LVal W1Val W2Val H2Val XVal dOfNP nuOfNP rOfP sOfP wOfP
  ring

/-- Exact polynomial identity `Z - e H_2 = r T_0 + T_1`, proving `𝔼[Z | Y] = e Ĥ_2`
directly from the posterior recurrence without differentiating `f_y(p)` twice. -/
lemma ZVal_sub_e_H2_eq {n : ℕ} (p : ℝ) (ω : Config n) :
    ZVal p ω - eOfNP n p * H2Val p ω = rOfP p * T0Val p ω + T1Val p ω := by
  unfold ZVal eOfNP H2Val H3Val LVal LPrimeVal W1Val W2Val betaDW T0Val T1Val TfVal
    alphaVal betaVal XVal nuOfNP rOfP sOfP wOfP
  ring

/-! ### Endpoint cells, exact transition kernel, and exact derivatives -/

/-- Endpoint cell `{ω : N_0(ω) = i ∧ N_Δ(ω) = j}`. -/
def cellSet (n i j : ℕ) : Finset (Config n) :=
  Finset.univ.filter fun ω : Config n => N0 ω = i ∧ N1 ω = j

/-- Joint endpoint mass `f_{(i,j)}(p) = ∑_{ω ∈ cell(i,j)} W(p, ω)`. -/
def cellMass (n : ℕ) (p : ℝ) (i j : ℕ) : ℝ :=
  ∑ ω ∈ cellSet n i j, configWeight n p ω

/-- Unnormalized cell sum `∑_{ω ∈ cell(i,j)} W(p, ω) F(ω)`. -/
def cellSum (n : ℕ) (p : ℝ) (i j : ℕ) (F : Config n → ℝ) : ℝ :=
  ∑ ω ∈ cellSet n i j, configWeight n p ω * F ω

/-- Squared L² norm of the endpoint conditional expectation `𝔼[(𝔼[F | N_0, N_Δ])^2]`. -/
def condSqNorm (n : ℕ) (p : ℝ) (F : Config n → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
    (cellSum n p i j F) ^ 2 / cellMass n p i j

/-- Stationary binomial distribution `π_n(i) = C(n, i) / 2^n`. -/
def ehrenfestPi (n i : ℕ) : ℝ := (n.choose i : ℝ) / (2 : ℝ) ^ n

/-- Exact Ehrenfest transition kernel `P_t(i, j)` parameterized by `p` (Eq. `eq:transition`). -/
def ehrenfestKernel (n : ℕ) (p : ℝ) (i j : ℕ) : ℝ :=
  ∑ v ∈ Finset.range (i + 1),
    if i ≤ j + v ∧ j + v ≤ n then
      ((n - i).choose (j + v - i) : ℝ) * (i.choose v : ℝ) *
        p ^ (2 * v + j - i) * (1 - p) ^ (n - (2 * v + j - i))
    else 0

/-- Exact combinatorial identity: every configuration cell `(i, j)` has strictly positive
mass for `0 ≤ i, j ≤ n` and `0 < p < 1`. -/
lemma cellMass_pos {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < cellMass n p i j := by
  let ω0 : Config n := fun k => (decide (k.val < i), decide (k.val < j))
  have hN0 : N0 ω0 = i := by
    unfold N0
    have hfilt : (Finset.univ.filter fun k : Fin n => (ω0 k).1 = true) =
        Finset.univ.filter fun k : Fin n => k.val < i := by
      ext k; simp [ω0]
    rw [hfilt]
    have hcard : (Finset.univ.filter fun k : Fin n => k.val < i).card =
        (Finset.range i).card := by
      refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
      · intro k hk; exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
      · intro k1 _ k2 _ heq; exact Fin.ext heq
      · intro m hm
        have hmi : m < i := Finset.mem_range.mp hm
        exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmi⟩, rfl⟩
    rw [hcard, Finset.card_range]
  have hN1 : N1 ω0 = j := by
    unfold N1
    have hfilt : (Finset.univ.filter fun k : Fin n => (ω0 k).2 = true) =
        Finset.univ.filter fun k : Fin n => k.val < j := by
      ext k; simp [ω0]
    rw [hfilt]
    have hcard : (Finset.univ.filter fun k : Fin n => k.val < j).card =
        (Finset.range j).card := by
      refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
      · intro k hk; exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
      · intro k1 _ k2 _ heq; exact Fin.ext heq
      · intro m hm
        have hmj : m < j := Finset.mem_range.mp hm
        exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmj⟩, rfl⟩
    rw [hcard, Finset.card_range]
  have hmem : ω0 ∈ cellSet n i j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hN0, hN1⟩
  have hpos : 0 < configWeight n p ω0 := configWeight_pos hp0 hp1 ω0
  have hle : configWeight n p ω0 ≤ cellMass n p i j :=
    Finset.single_le_sum (fun ω _ => le_of_lt (configWeight_pos hp0 hp1 ω)) hmem
  linarith

/-- Partition of `configExp` into endpoint cells `(i, j)`. -/
lemma configExp_eq_sum_cellSum (n : ℕ) (p : ℝ) (F : Config n → ℝ) :
    configExp n p F =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), cellSum n p i j F := by
  unfold configExp cellSum cellSet
  have hpart : ∀ ω : Config n,
      configWeight n p ω * F ω =
        ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          if N0 ω = i ∧ N1 ω = j then configWeight n p ω * F ω else 0 := by
    intro ω
    have hi : N0 ω ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le (N0_le ω))
    have hj : N1 ω ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le (N1_le ω))
    rw [Finset.sum_eq_single (N0 ω)]
    · rw [Finset.sum_eq_single (N1 ω)]
      · simp
      · intro j _ hne; rw [if_neg (fun hc => hne hc.2.symm)]
      · intro hnot; exact absurd hj hnot
    · intro i _ hne
      apply Finset.sum_eq_zero; intro j _
      rw [if_neg (fun hc => hne hc.1.symm)]
    · intro hnot; exact absurd hi hnot
  rw [Finset.sum_congr rfl (fun ω _ => hpart ω)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  rw [Finset.sum_filter]

/-- Exact combinatorial cell-sum formula for any function of the flip count `MCount`:
`cellSum n p i j (fun ω => f (MCount ω))` equals the `π_n(i)`-weighted binomial sum. -/
theorem cellSum_of_MCount {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) (p : ℝ) (f : ℕ → ℝ) :
    cellSum n p i j (fun ω => f (MCount ω)) =
      ehrenfestPi n i *
        ∑ v ∈ Finset.range (i + 1),
          if i ≤ j + v ∧ j + v ≤ n then
            ((n - i).choose (j + v - i) : ℝ) * (i.choose v : ℝ) *
              p ^ (2 * v + j - i) * (1 - p) ^ (n - (2 * v + j - i)) * f (2 * v + j - i)
          else 0 := by
  -- Partition cellSet n i j by v = k4 ω ∈ range (i + 1)
  have hpart : cellSum n p i j (fun ω => f (MCount ω)) =
      ∑ v ∈ Finset.range (i + 1),
        ∑ ω ∈ (cellSet n i j).filter (fun ω => k4 ω = v), configWeight n p ω * f (MCount ω) := by
    unfold cellSum
    have hsplit : ∀ ω ∈ cellSet n i j,
        configWeight n p ω * f (MCount ω) =
          ∑ v ∈ Finset.range (i + 1),
            if k4 ω = v then configWeight n p ω * f (MCount ω) else 0 := by
      intro ω hω
      have hN0 : N0 ω = i := (Finset.mem_filter.mp hω).2.1
      have hk4_le : k4 ω ≤ i := by have := N0_eq_k2_add_k4 ω; omega
      have hmem : k4 ω ∈ Finset.range (i + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk4_le)
      rw [Finset.sum_eq_single (k4 ω)]
      · simp
      · intro v _ hne; rw [if_neg (Ne.symm hne)]
      · intro hnot; exact absurd hmem hnot
    rw [Finset.sum_congr rfl hsplit, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro v _
    rw [Finset.sum_filter]
  -- Count configurations with N0 = i, N1 = j, k4 = v via powersetCard
  have hcard_fiber : ∀ v ∈ Finset.range (i + 1),
      i ≤ j + v → j + v ≤ n →
      ((cellSet n i j).filter (fun ω => k4 ω = v)).card =
        n.choose i * ((n - i).choose (j + v - i) * i.choose v) := by
    intro v hv hij hjn
    let T := ((Finset.univ : Finset (Fin n)).powersetCard i).sigma
      (fun S₀ => S₀.powersetCard v ×ˢ S₀ᶜ.powersetCard (j + v - i))
    have hT_card : T.card = n.choose i * ((n - i).choose (j + v - i) * i.choose v) := by
      dsimp [T]
      rw [Finset.card_sigma]
      have hinner : ∀ S₀ ∈ (Finset.univ : Finset (Fin n)).powersetCard i,
          (S₀.powersetCard v ×ˢ S₀ᶜ.powersetCard (j + v - i)).card =
            (n - i).choose (j + v - i) * i.choose v := by
        intro S₀ hS₀
        have hS₀_card : S₀.card = i := (Finset.mem_powersetCard.mp hS₀).2
        have hSc_card : S₀ᶜ.card = n - i := by
          rw [Finset.card_compl, Fintype.card_fin, hS₀_card]
        rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
          hS₀_card, hSc_card, mul_comm]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin]
      simp [smul_eq_mul]
    rw [← hT_card]
    refine Finset.card_bij
      (fun ω _ =>
        ⟨Finset.univ.filter (fun k : Fin n => (ω k).1 = true),
         (Finset.univ.filter (fun k : Fin n => ω k = (true, false)),
          Finset.univ.filter (fun k : Fin n => ω k = (false, true)))⟩)
      ?_ ?_ ?_
    · intro ω hω
      have hω1 := Finset.mem_filter.mp hω
      have hω2 := Finset.mem_filter.mp hω1.1
      have hN0 : N0 ω = i := hω2.2.1
      have hN1 : N1 ω = j := hω2.2.2
      have hk4 : k4 ω = v := hω1.2
      have hk3 : k3 ω = j + v - i := by
        have := N0_eq_k2_add_k4 ω
        have := N1_eq_k2_add_k3 ω
        omega
      dsimp [T]
      rw [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_product,
        Finset.mem_powersetCard, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, hN0⟩, ⟨?_, hk4⟩, ⟨?_, hk3⟩⟩
      · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        rw [hk]
      · intro k hk; simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        rw [hk]; simp
    · intro ω₁ _ ω₂ _ heq
      have hS0 : (Finset.univ.filter fun k : Fin n => (ω₁ k).1 = true) =
          Finset.univ.filter fun k : Fin n => (ω₂ k).1 = true := congrArg Sigma.fst heq
      have hVU : (Finset.univ.filter fun k : Fin n => ω₁ k = (true, false),
          Finset.univ.filter fun k : Fin n => ω₁ k = (false, true)) =
          (Finset.univ.filter fun k : Fin n => ω₂ k = (true, false),
          Finset.univ.filter fun k : Fin n => ω₂ k = (false, true)) := congrArg Sigma.snd heq
      have hV := congrArg Prod.fst hVU
      have hU := congrArg Prod.snd hVU
      dsimp only at hV hU
      funext k
      have hk1 : (ω₁ k).1 = (ω₂ k).1 := by
        have hmem : (k ∈ Finset.univ.filter fun k : Fin n => (ω₁ k).1 = true) ↔
            (k ∈ Finset.univ.filter fun k : Fin n => (ω₂ k).1 = true) := by rw [hS0]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        cases h1 : (ω₁ k).1 <;> cases h2 : (ω₂ k).1 <;> simp_all
      have hkV : (ω₁ k = (true, false)) ↔ (ω₂ k = (true, false)) := by
        have hmem : (k ∈ Finset.univ.filter fun k : Fin n => ω₁ k = (true, false)) ↔
            (k ∈ Finset.univ.filter fun k : Fin n => ω₂ k = (true, false)) := by rw [hV]
        simpa using hmem
      have hkU : (ω₁ k = (false, true)) ↔ (ω₂ k = (false, true)) := by
        have hmem : (k ∈ Finset.univ.filter fun k : Fin n => ω₁ k = (false, true)) ↔
            (k ∈ Finset.univ.filter fun k : Fin n => ω₂ k = (false, true)) := by rw [hU]
        simpa using hmem
      rcases h1 : ω₁ k with ⟨a1, b1⟩
      rcases h2 : ω₂ k with ⟨a2, b2⟩
      rw [h1, h2] at hk1 hkV hkU
      cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> simp_all
    · rintro ⟨S₀, V, U⟩ hmem
      dsimp [T] at hmem
      rw [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_product,
        Finset.mem_powersetCard, Finset.mem_powersetCard] at hmem
      rcases hmem with ⟨⟨_, hS0c⟩, ⟨hVS0, hVc⟩, ⟨hUS0c, hUc⟩⟩
      let ω : Config n := fun k =>
        (decide (k ∈ S₀), if k ∈ S₀ then decide (k ∉ V) else decide (k ∈ U))
      have hf1 : (Finset.univ.filter fun k : Fin n => (ω k).1 = true) = S₀ := by
        ext k; simp [ω]
      have hfV : (Finset.univ.filter fun k : Fin n => ω k = (true, false)) = V := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ω, Prod.mk.injEq]
        constructor
        · rintro ⟨h1, h2⟩
          have hkS : k ∈ S₀ := of_decide_eq_true h1
          rw [if_pos hkS] at h2
          exact not_not.mp (of_decide_eq_false h2)
        · intro hkV
          have hkS : k ∈ S₀ := hVS0 hkV
          simp [hkS, hkV]
      have hfU : (Finset.univ.filter fun k : Fin n => ω k = (false, true)) = U := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ω, Prod.mk.injEq]
        constructor
        · rintro ⟨h1, h2⟩
          have hkS : k ∉ S₀ := of_decide_eq_false h1
          rw [if_neg hkS] at h2
          exact of_decide_eq_true h2
        · intro hkU
          have hkS : k ∉ S₀ := Finset.mem_compl.mp (hUS0c hkU)
          simp [hkS, hkU]
      have hf2 : (Finset.univ.filter fun k : Fin n => ω k = (true, true)) = S₀ \ V := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, ω,
          Prod.mk.injEq]
        constructor
        · rintro ⟨h1, h2⟩
          have hkS : k ∈ S₀ := of_decide_eq_true h1
          rw [if_pos hkS] at h2
          exact ⟨hkS, of_decide_eq_true h2⟩
        · rintro ⟨hkS, hkV⟩
          simp [hkS, hkV]
      have hN0ω : N0 ω = i := by unfold N0; rw [hf1, hS0c]
      have hk4ω : k4 ω = v := by unfold k4; rw [hfV, hVc]
      have hk3ω : k3 ω = j + v - i := by unfold k3; rw [hfU, hUc]
      have hk2ω : k2 ω = i - v := by
        unfold k2
        rw [hf2]
        have hdisj : Disjoint (S₀ \ V) V := by
          rw [Finset.disjoint_left]; intro k hk1 hk2
          exact (Finset.mem_sdiff.mp hk1).2 hk2
        have hunion : (S₀ \ V) ∪ V = S₀ := by
          ext k
          by_cases hk : k ∈ V
          · simp [hk, hVS0 hk]
          · simp [hk]
        have hcard := Finset.card_union_of_disjoint hdisj
        rw [hunion, hS0c, hVc] at hcard
        omega
      have hvi : v ≤ i := Nat.le_of_lt_succ (Finset.mem_range.mp hv)
      have hN1ω : N1 ω = j := by rw [N1_eq_k2_add_k3, hk2ω, hk3ω]; omega
      have hcell : ω ∈ cellSet n i j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hN0ω, hN1ω⟩
      refine ⟨ω, Finset.mem_filter.mpr ⟨hcell, hk4ω⟩, ?_⟩
      rw [hf1, hfV, hfU]
  -- Assemble the partitioned sum
  rw [hpart]
  unfold ehrenfestPi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v hv
  by_cases hcond : i ≤ j + v ∧ j + v ≤ n
  · rw [if_pos hcond]
    have hconst : ∀ ω ∈ (cellSet n i j).filter (fun ω => k4 ω = v),
        configWeight n p ω * f (MCount ω) =
          ((1 : ℝ) / (2 : ℝ) ^ n) * p ^ (2 * v + j - i) * (1 - p) ^ (n - (2 * v + j - i)) *
            f (2 * v + j - i) := by
      intro ω hω
      have h1 := Finset.mem_filter.mp hω
      have h2 := Finset.mem_filter.mp h1.1
      have hM : MCount ω = 2 * v + j - i := by
        have := N0_eq_k2_add_k4 ω
        have := N1_eq_k2_add_k3 ω
        have := MCount_eq_k3_add_k4 ω
        have := h2.2.1; have := h2.2.2; have := h1.2
        omega
      rw [configWeight_eq_pow, hM]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard_fiber v hv hcond.1 hcond.2]
    simp only [nsmul_eq_mul, Nat.cast_mul]
    ring
  · rw [if_neg hcond, mul_zero]
    apply Finset.sum_eq_zero
    intro ω hω
    exfalso
    have h1 := Finset.mem_filter.mp hω
    have h2 := Finset.mem_filter.mp h1.1
    have := N0_eq_k2_add_k4 ω
    have := N1_eq_k2_add_k3 ω
    have := k1_add_k2_eq_sub_MCount ω
    have := MCount_eq_k3_add_k4 ω
    have := h2.2.1; have := h2.2.2; have := h1.2
    omega

/-- Exact combinatorial identity `cellMass n p i j = π_n(i) * P_t(i, j)` (Eq. `eq:transition`). -/
theorem cellMass_eq_pi_mul_kernel {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) (p : ℝ) :
    cellMass n p i j = ehrenfestPi n i * ehrenfestKernel n p i j := by
  have h := cellSum_of_MCount hi hj p (fun _ => 1)
  have hL : cellSum n p i j (fun _ => (1 : ℝ)) = cellMass n p i j := by
    unfold cellSum cellMass; simp
  rw [hL] at h
  rw [h]
  unfold ehrenfestKernel
  congr 1
  apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring

/-! ### Exact time derivative of `cellMass` and backward Kolmogorov equation -/

/-- Helper: finite-product derivative rule (self-contained by `Finset.induction_on`). -/
private lemma hasDerivAt_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f f' : ι → ℝ → ℝ) (t : ℝ)
    (hf : ∀ k ∈ s, HasDerivAt (f k) (f' k t) t) :
    HasDerivAt (fun x => ∏ k ∈ s, f k x)
      (∑ k ∈ s, f' k t * ∏ l ∈ s.erase k, f l t) t := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact hasDerivAt_const t (1 : ℝ)
  | @insert a s ha ih =>
    have ha' : HasDerivAt (f a) (f' a t) t := hf a (Finset.mem_insert_self a s)
    have hs' := ih (fun k hk => hf k (Finset.mem_insert_of_mem hk))
    have hmul := ha'.mul hs'
    have hfun : (fun x => ∏ k ∈ insert a s, f k x) =
        fun x => f a x * ∏ k ∈ s, f k x := by
      ext x; exact Finset.prod_insert ha
    rw [hfun]
    refine hasDerivAt_of_eq hmul ?_
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    have hka : k ≠ a := fun hc => ha (hc ▸ hk)
    have herase : (insert a s).erase k = insert a (s.erase k) := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_insert]
      by_cases hxa : x = a
      · subst hxa; simp [hka.symm]
      · simp [hxa]
    rw [herase, Finset.prod_insert (by
      intro hc; exact ha (Finset.mem_of_mem_erase hc))]
    ring

/-- Helper: finite-sum derivative rule (self-contained by `Finset.induction_on`). -/
private lemma hasDerivAt_finset_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f f' : ι → ℝ → ℝ) (t : ℝ)
    (hf : ∀ k ∈ s, HasDerivAt (f k) (f' k t) t) :
    HasDerivAt (fun x => ∑ k ∈ s, f k x) (∑ k ∈ s, f' k t) t := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact hasDerivAt_const t (0 : ℝ)
  | @insert a s ha ih =>
    have ha' := hf a (Finset.mem_insert_self a s)
    have hs' := ih (fun k hk => hf k (Finset.mem_insert_of_mem hk))
    have hfun : (fun x => ∑ k ∈ insert a s, f k x) =
        fun x => f a x + ∑ k ∈ s, f k x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun]
    refine hasDerivAt_of_eq (ha'.add hs') ?_
    rw [Finset.sum_insert ha]

lemma hasDerivAt_pOfTime (t : ℝ) :
    HasDerivAt pOfTime (rOfP (pOfTime t)) t := by
  rw [rOfP_pOfTime]
  unfold pOfTime
  have h1 : HasDerivAt (fun x => -2 * x) (-2 * 1) t := (hasDerivAt_id t).const_mul (-2)
  have h2 : HasDerivAt (fun x => Real.exp (-2 * x)) (Real.exp (-2 * t) * (-2 * 1)) t :=
    (Real.hasDerivAt_exp (-2 * t)).comp t h1
  have h3 := ((hasDerivAt_const t (1 : ℝ)).sub h2).div_const 2
  refine hasDerivAt_of_eq h3 ?_
  ring

lemma hasDerivAt_particleWeight_score (c : Bool × Bool) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x => particleWeight (pOfTime x) c)
      ((rOfP (pOfTime t) / wOfP (pOfTime t)) *
        ((if c.1 ≠ c.2 then (1 : ℝ) else 0) - pOfTime t) *
        particleWeight (pOfTime t) c) t := by
  have hp := hasDerivAt_pOfTime t
  have hp0 := pOfTime_pos ht
  have hp1 : pOfTime t < 1 := by linarith [pOfTime_lt_half (t := t)]
  unfold particleWeight
  by_cases h : c.1 = c.2
  · simp only [h, ↓reduceIte, ne_eq, not_true_eq_false]
    have hd := ((hasDerivAt_const t (1 : ℝ)).sub hp).div_const 2
    refine hasDerivAt_of_eq hd ?_
    unfold wOfP
    have hne1 : 1 - pOfTime t ≠ 0 := by linarith
    have hne2 : pOfTime t ≠ 0 := ne_of_gt hp0
    field_simp
    ring
  · simp only [h, ↓reduceIte, ne_eq, not_false_eq_true]
    have hd := hp.div_const 2
    refine hasDerivAt_of_eq hd ?_
    unfold wOfP
    have hne1 : 1 - pOfTime t ≠ 0 := by linarith
    have hne2 : pOfTime t ≠ 0 := ne_of_gt hp0
    field_simp

lemma hasDerivAt_configWeight_score {n : ℕ} (ω : Config n) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x => configWeight n (pOfTime x) ω)
      ((rOfP (pOfTime t) / wOfP (pOfTime t)) * configWeight n (pOfTime t) ω *
        XVal (pOfTime t) ω) t := by
  unfold configWeight
  have hprod := hasDerivAt_finset_prod Finset.univ
    (fun k x => particleWeight (pOfTime x) (ω k))
    (fun k x => (rOfP (pOfTime x) / wOfP (pOfTime x)) *
      ((if (ω k).1 ≠ (ω k).2 then (1 : ℝ) else 0) - pOfTime x) *
      particleWeight (pOfTime x) (ω k))
    t (fun k _ => hasDerivAt_particleWeight_score (ω k) ht)
  refine hasDerivAt_of_eq hprod ?_
  have hterm : ∀ k : Fin n,
      (rOfP (pOfTime t) / wOfP (pOfTime t)) *
        ((if (ω k).1 ≠ (ω k).2 then (1 : ℝ) else 0) - pOfTime t) *
        particleWeight (pOfTime t) (ω k) *
        ∏ l ∈ Finset.univ.erase k, particleWeight (pOfTime t) (ω l) =
      (rOfP (pOfTime t) / wOfP (pOfTime t)) * (∏ l : Fin n, particleWeight (pOfTime t) (ω l)) *
        ((if (ω k).1 ≠ (ω k).2 then (1 : ℝ) else 0) - pOfTime t) := by
    intro k
    have hmul := Finset.mul_prod_erase Finset.univ
      (fun l => particleWeight (pOfTime t) (ω l)) (Finset.mem_univ k)
    calc (rOfP (pOfTime t) / wOfP (pOfTime t)) *
          ((if (ω k).1 ≠ (ω k).2 then (1 : ℝ) else 0) - pOfTime t) *
          particleWeight (pOfTime t) (ω k) *
          ∏ l ∈ Finset.univ.erase k, particleWeight (pOfTime t) (ω l)
        = (rOfP (pOfTime t) / wOfP (pOfTime t)) *
          (particleWeight (pOfTime t) (ω k) *
            ∏ l ∈ Finset.univ.erase k, particleWeight (pOfTime t) (ω l)) *
          ((if (ω k).1 ≠ (ω k).2 then (1 : ℝ) else 0) - pOfTime t) := by ring
      _ = (rOfP (pOfTime t) / wOfP (pOfTime t)) * (∏ l : Fin n, particleWeight (pOfTime t) (ω l)) *
          ((if (ω k).1 ≠ (ω k).2 then (1 : ℝ) else 0) - pOfTime t) := by rw [hmul]
  rw [Finset.sum_congr rfl (fun k _ => hterm k), ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  unfold XVal MCount
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one]

/-- Exact time derivative of the joint endpoint mass `f_{(i,j)}(p(t))`
(Appendix E, Eq. `eq:residual-latent-score`). -/
theorem hasDerivAt_cellMass_time (n i j : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x => cellMass n (pOfTime x) i j)
      ((rOfP (pOfTime t) / wOfP (pOfTime t)) * cellSum n (pOfTime t) i j (XVal (pOfTime t))) t := by
  unfold cellMass cellSum
  have hsum := hasDerivAt_finset_sum (cellSet n i j)
    (fun ω x => configWeight n (pOfTime x) ω)
    (fun ω x => (rOfP (pOfTime x) / wOfP (pOfTime x)) *
      configWeight n (pOfTime x) ω * XVal (pOfTime x) ω)
    t (fun ω _ => hasDerivAt_configWeight_score ω ht)
  refine hasDerivAt_of_eq hsum ?_
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω _; ring

/-- Exact backward Kolmogorov derivative identity for a single particle weight:
`d/dt q(x, y) = q(!x, y) - q(x, y)`. -/
private lemma hasDerivAt_particleWeight_flip (c : Bool × Bool) (t : ℝ) :
    HasDerivAt (fun x => particleWeight (pOfTime x) c)
      (particleWeight (pOfTime t) (!c.1, c.2) - particleWeight (pOfTime t) c) t := by
  have hp := hasDerivAt_pOfTime t
  rcases c with ⟨a, b⟩
  cases a <;> cases b <;>
  · unfold particleWeight
    simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true]
    first
      | (have hd := ((hasDerivAt_const t (1 : ℝ)).sub hp).div_const 2
         refine hasDerivAt_of_eq hd ?_; unfold rOfP; ring)
      | (have hd := hp.div_const 2
         refine hasDerivAt_of_eq hd ?_; unfold rOfP; ring)

/-- Flip the initial state of particle `k` in configuration `ω`. -/
def flipInit {n : ℕ} (k : Fin n) (ω : Config n) : Config n :=
  Function.update ω k (!(ω k).1, (ω k).2)

private lemma flipInit_involutive {n : ℕ} (k : Fin n) :
    Function.Involutive (flipInit (n := n) k) := by
  intro ω
  funext l
  unfold flipInit
  by_cases h : l = k
  · subst h; simp
  · simp [h]

private lemma flipInit_N1 {n : ℕ} (k : Fin n) (ω : Config n) :
    N1 (flipInit k ω) = N1 ω := by
  unfold N1 flipInit
  congr 1; ext l
  by_cases h : l = k
  · subst h; simp
  · simp [h]

private lemma flipInit_N0_true {n : ℕ} {k : Fin n} {ω : Config n} (hk : (ω k).1 = true) :
    N0 (flipInit k ω) + 1 = N0 ω := by
  unfold N0 flipInit
  have hmem : k ∈ Finset.univ.filter (fun l : Fin n => (ω l).1 = true) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
  have hfilt : (Finset.univ.filter fun l : Fin n =>
      (Function.update ω k (!(ω k).1, (ω k).2) l).1 = true) =
      (Finset.univ.filter fun l : Fin n => (ω l).1 = true).erase k := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases h : l = k
    · subst h; simp [hk]
    · simp [h]
  rw [hfilt, Finset.card_erase_add_one hmem]

private lemma flipInit_N0_false {n : ℕ} {k : Fin n} {ω : Config n} (hk : (ω k).1 = false) :
    N0 (flipInit k ω) = N0 ω + 1 := by
  have h1 : ((flipInit k ω) k).1 = true := by simp [flipInit, hk]
  have h2 := flipInit_N0_true h1
  rw [flipInit_involutive k ω] at h2
  exact h2.symm

/-- Exact backward Kolmogorov equation for the Ehrenfest transition kernel `P_t(i, j)`:
`∂_t P_t(i, j) = -n P_t(i, j) + i P_t(i - 1, j) + (n - i) P_t(i + 1, j)` (checked in
`checks/check_envelope.py`). -/
theorem hasDerivAt_ehrenfestKernel_backward {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) (t : ℝ) :
    HasDerivAt (fun x => ehrenfestKernel n (pOfTime x) i j)
      (-(n : ℝ) * ehrenfestKernel n (pOfTime t) i j +
        (i : ℝ) * (if 1 ≤ i then ehrenfestKernel n (pOfTime t) (i - 1) j else 0) +
        ((n - i : ℕ) : ℝ) * (if i < n then ehrenfestKernel n (pOfTime t) (i + 1) j else 0)) t := by
  -- First differentiate cellMass n (pOfTime x) i j via flipInit
  have hcm : HasDerivAt (fun x => cellMass n (pOfTime x) i j)
      (-(n : ℝ) * cellMass n (pOfTime t) i j +
        ((n - (i - 1) : ℕ) : ℝ) * (if 1 ≤ i then cellMass n (pOfTime t) (i - 1) j else 0) +
        ((i + 1 : ℕ) : ℝ) * (if i < n then cellMass n (pOfTime t) (i + 1) j else 0)) t := by
    have hω : ∀ ω : Config n,
        HasDerivAt (fun x => configWeight n (pOfTime x) ω)
          ((∑ k : Fin n, configWeight n (pOfTime t) (flipInit k ω)) -
            (n : ℝ) * configWeight n (pOfTime t) ω) t := by
      intro ω
      unfold configWeight
      have hprod := hasDerivAt_finset_prod Finset.univ
        (fun k x => particleWeight (pOfTime x) (ω k))
        (fun k x => particleWeight (pOfTime x) (!(ω k).1, (ω k).2) -
          particleWeight (pOfTime x) (ω k))
        t (fun k _ => hasDerivAt_particleWeight_flip (ω k) t)
      refine hasDerivAt_of_eq hprod ?_
      have hterm : ∀ k : Fin n,
          (particleWeight (pOfTime t) (!(ω k).1, (ω k).2) -
            particleWeight (pOfTime t) (ω k)) *
            ∏ l ∈ Finset.univ.erase k, particleWeight (pOfTime t) (ω l) =
          (∏ l : Fin n, particleWeight (pOfTime t) (flipInit k ω l)) -
            ∏ l : Fin n, particleWeight (pOfTime t) (ω l) := by
        intro k
        rw [sub_mul]
        have h1 : particleWeight (pOfTime t) (!(ω k).1, (ω k).2) *
            ∏ l ∈ Finset.univ.erase k, particleWeight (pOfTime t) (ω l) =
            ∏ l : Fin n, particleWeight (pOfTime t) (flipInit k ω l) := by
          rw [← Finset.mul_prod_erase Finset.univ
            (fun l => particleWeight (pOfTime t) (flipInit k ω l)) (Finset.mem_univ k)]
          congr 1
          · simp [flipInit]
          · apply Finset.prod_congr rfl
            intro l hl
            have hlk : l ≠ k := (Finset.mem_erase.mp hl).1
            simp [flipInit, hlk]
        have h2 := Finset.mul_prod_erase Finset.univ
          (fun l => particleWeight (pOfTime t) (ω l)) (Finset.mem_univ k)
        rw [h1, h2]
      rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      simp [nsmul_eq_mul]
    unfold cellMass
    have hsum := hasDerivAt_finset_sum (cellSet n i j)
      (fun ω x => configWeight n (pOfTime x) ω)
      (fun ω x => (∑ k : Fin n, configWeight n (pOfTime x) (flipInit k ω)) -
        (n : ℝ) * configWeight n (pOfTime x) ω)
      t (fun ω _ => hω ω)
    refine hasDerivAt_of_eq hsum ?_
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    -- Re-index ∑_{ω ∈ cell(i,j)} ∑_k W(flipInit k ω) using involution (ω, k) ↦ (flipInit k ω, k)
    have hswap :
        ∑ ω ∈ cellSet n i j, ∑ k : Fin n, configWeight n (pOfTime t) (flipInit k ω) =
        ((n - (i - 1) : ℕ) : ℝ) * (if 1 ≤ i then cellMass n (pOfTime t) (i - 1) j else 0) +
        ((i + 1 : ℕ) : ℝ) * (if i < n then cellMass n (pOfTime t) (i + 1) j else 0) := by
      have hfilt : (∑ ω ∈ cellSet n i j, ∑ k : Fin n, configWeight n (pOfTime t) (flipInit k ω)) =
          ∑ p : Config n × Fin n,
            if N0 p.1 = i ∧ N1 p.1 = j then configWeight n (pOfTime t) (flipInit p.2 p.1) else 0 := by
        rw [Fintype.sum_prod_type]
        unfold cellSet
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro ω _
        split_ifs <;> simp
      let inv : Equiv.Perm (Config n × Fin n) :=
        { toFun := fun p => (flipInit p.2 p.1, p.2)
          invFun := fun p => (flipInit p.2 p.1, p.2)
          left_inv := fun ⟨ω, k⟩ => by simp [flipInit_involutive k ω]
          right_inv := fun ⟨ω, k⟩ => by simp [flipInit_involutive k ω] }
      rw [hfilt]
      rw [← Fintype.sum_equiv inv
        (fun p => if N0 (flipInit p.2 p.1) = i ∧ N1 p.1 = j
          then configWeight n (pOfTime t) p.1 else 0)
        (fun p => if N0 p.1 = i ∧ N1 p.1 = j
          then configWeight n (pOfTime t) (flipInit p.2 p.1) else 0)
        (fun ⟨ω, k⟩ => by
          change (if N0 (flipInit k ω) = i ∧ N1 ω = j then configWeight n (pOfTime t) ω else 0) =
            if N0 (flipInit k ω) = i ∧ N1 (flipInit k ω) = j
            then configWeight n (pOfTime t) (flipInit k (flipInit k ω)) else 0
          rw [flipInit_N1 k ω, flipInit_involutive k ω])]
      rw [Fintype.sum_prod_type]
      -- Split each ω by (ω k).1 = false (N0 = i - 1) vs (ω k).1 = true (N0 = i + 1)
      have hinner : ∀ ω : Config n,
          (∑ k : Fin n, if N0 (flipInit k ω) = i ∧ N1 ω = j
            then configWeight n (pOfTime t) ω else 0) =
          (if 1 ≤ i ∧ N0 ω = i - 1 ∧ N1 ω = j
            then ((n - (i - 1) : ℕ) : ℝ) * configWeight n (pOfTime t) ω else 0) +
          (if i < n ∧ N0 ω = i + 1 ∧ N1 ω = j
            then ((i + 1 : ℕ) : ℝ) * configWeight n (pOfTime t) ω else 0) := by
        intro ω
        have hsplitk : ∀ k : Fin n,
            (if N0 (flipInit k ω) = i ∧ N1 ω = j then configWeight n (pOfTime t) ω else 0) =
            (if (ω k).1 = false ∧ 1 ≤ i ∧ N0 ω = i - 1 ∧ N1 ω = j
              then configWeight n (pOfTime t) ω else 0) +
            (if (ω k).1 = true ∧ i < n ∧ N0 ω = i + 1 ∧ N1 ω = j
              then configWeight n (pOfTime t) ω else 0) := by
          intro k
          cases hwk : (ω k).1
          · have hN := flipInit_N0_false hwk
            have hiff : (N0 (flipInit k ω) = i ∧ N1 ω = j) ↔
                (1 ≤ i ∧ N0 ω = i - 1 ∧ N1 ω = j) := by omega
            simp [hwk, hiff]
          · have hN := flipInit_N0_true hwk
            have hle := N0_le ω
            have hiff : (N0 (flipInit k ω) = i ∧ N1 ω = j) ↔
                (i < n ∧ N0 ω = i + 1 ∧ N1 ω = j) := by omega
            simp [hwk, hiff]
        rw [Finset.sum_congr rfl (fun k _ => hsplitk k), Finset.sum_add_distrib]
        congr 1
        · by_cases hc : 1 ≤ i ∧ N0 ω = i - 1 ∧ N1 ω = j
          · rw [if_pos hc]
            have hrew : ∀ k : Fin n,
                (if (ω k).1 = false ∧ 1 ≤ i ∧ N0 ω = i - 1 ∧ N1 ω = j
                  then configWeight n (pOfTime t) ω else 0) =
                if (ω k).1 = false then configWeight n (pOfTime t) ω else 0 := by
              intro k; simp [hc]
            rw [Finset.sum_congr rfl (fun k _ => hrew k), ← Finset.sum_filter,
              Finset.sum_const, nsmul_eq_mul]
            congr 1
            have hcard : (Finset.univ.filter fun k : Fin n => (ω k).1 = false).card =
                n - N0 ω := by
              have hcomp : (Finset.univ.filter fun k : Fin n => (ω k).1 = false) =
                  (Finset.univ.filter fun k : Fin n => (ω k).1 = true)ᶜ := by
                ext k; cases (ω k).1 <;> simp
              rw [hcomp, Finset.card_compl, Fintype.card_fin]; rfl
            rw [hcard, hc.2.1]
          · rw [if_neg hc]
            apply Finset.sum_eq_zero; intro k _; rw [if_neg (fun h => hc h.2)]
        · by_cases hc : i < n ∧ N0 ω = i + 1 ∧ N1 ω = j
          · rw [if_pos hc]
            have hrew : ∀ k : Fin n,
                (if (ω k).1 = true ∧ i < n ∧ N0 ω = i + 1 ∧ N1 ω = j
                  then configWeight n (pOfTime t) ω else 0) =
                if (ω k).1 = true then configWeight n (pOfTime t) ω else 0 := by
              intro k; simp [hc]
            rw [Finset.sum_congr rfl (fun k _ => hrew k), ← Finset.sum_filter,
              Finset.sum_const, nsmul_eq_mul]
            congr 1
            exact congrArg Nat.cast hc.2.1
          · rw [if_neg hc]
            apply Finset.sum_eq_zero; intro k _; rw [if_neg (fun h => hc h.2)]
      rw [Finset.sum_congr rfl (fun ω _ => hinner ω), Finset.sum_add_distrib]
      congr 1
      · by_cases hi1 : 1 ≤ i
        · rw [if_pos hi1]
          unfold cellMass cellSet
          rw [Finset.mul_sum, Finset.sum_filter]
          apply Finset.sum_congr rfl; intro ω _
          simp [hi1]
        · rw [if_neg hi1, mul_zero]
          apply Finset.sum_eq_zero; intro ω _; simp [hi1]
      · by_cases hin : i < n
        · rw [if_pos hin]
          unfold cellMass cellSet
          rw [Finset.mul_sum, Finset.sum_filter]
          apply Finset.sum_congr rfl; intro ω _
          simp [hin]
        · rw [if_neg hin, mul_zero]
          apply Finset.sum_eq_zero; intro ω _; simp [hin]
    rw [hswap]
    unfold cellMass
    ring
  -- Divide hcm by ehrenfestPi n i > 0 and rewrite using cellMass_eq_pi_mul_kernel
  have hpi_pos : 0 < ehrenfestPi n i := by
    unfold ehrenfestPi
    exact div_pos (Nat.cast_pos.mpr (Nat.choose_pos hi)) (by positivity)
  have hpi0 : ehrenfestPi n i ≠ 0 := ne_of_gt hpi_pos
  have hfun : (fun x => ehrenfestKernel n (pOfTime x) i j) =
      fun x => cellMass n (pOfTime x) i j / ehrenfestPi n i := by
    ext x
    rw [cellMass_eq_pi_mul_kernel hi hj (pOfTime x)]
    field_simp
  rw [hfun]
  have hdiv := hcm.div_const (ehrenfestPi n i)
  refine hasDerivAt_of_eq hdiv ?_
  rw [cellMass_eq_pi_mul_kernel hi hj (pOfTime t)]
  have hprev :
      ((n - (i - 1) : ℕ) : ℝ) * (if 1 ≤ i then cellMass n (pOfTime t) (i - 1) j else 0) =
      ehrenfestPi n i * ((i : ℝ) * (if 1 ≤ i then ehrenfestKernel n (pOfTime t) (i - 1) j else 0)) := by
    by_cases hi1 : 1 ≤ i
    · rw [if_pos hi1, if_pos hi1, cellMass_eq_pi_mul_kernel (by omega) hj]
      unfold ehrenfestPi
      have hchoose : n.choose (i - 1) * (n - (i - 1)) = n.choose i * i := by
        have h := Nat.choose_succ_right_eq n (i - 1)
        rw [Nat.sub_add_cancel hi1] at h
        exact h.symm
      have hcast : (n.choose (i - 1) : ℝ) * ((n - (i - 1) : ℕ) : ℝ) =
          (n.choose i : ℝ) * (i : ℝ) := by exact_mod_cast hchoose
      calc ((n - (i - 1) : ℕ) : ℝ) *
            ((n.choose (i - 1) : ℝ) / (2 : ℝ) ^ n * ehrenfestKernel n (pOfTime t) (i - 1) j)
          = ((n.choose (i - 1) : ℝ) * ((n - (i - 1) : ℕ) : ℝ)) / (2 : ℝ) ^ n *
              ehrenfestKernel n (pOfTime t) (i - 1) j := by ring
        _ = ((n.choose i : ℝ) * (i : ℝ)) / (2 : ℝ) ^ n *
              ehrenfestKernel n (pOfTime t) (i - 1) j := by rw [hcast]
        _ = (n.choose i : ℝ) / (2 : ℝ) ^ n * ((i : ℝ) * ehrenfestKernel n (pOfTime t) (i - 1) j) := by
              ring
    · rw [if_neg hi1, if_neg hi1]; ring
  have hnext :
      ((i + 1 : ℕ) : ℝ) * (if i < n then cellMass n (pOfTime t) (i + 1) j else 0) =
      ehrenfestPi n i *
        (((n - i : ℕ) : ℝ) * (if i < n then ehrenfestKernel n (pOfTime t) (i + 1) j else 0)) := by
    by_cases hin : i < n
    · rw [if_pos hin, if_pos hin, cellMass_eq_pi_mul_kernel (by omega) hj]
      unfold ehrenfestPi
      have hchoose : n.choose (i + 1) * (i + 1) = n.choose i * (n - i) :=
        Nat.choose_succ_right_eq n i
      have hcast : (n.choose (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ) =
          (n.choose i : ℝ) * ((n - i : ℕ) : ℝ) := by exact_mod_cast hchoose
      calc ((i + 1 : ℕ) : ℝ) *
            ((n.choose (i + 1) : ℝ) / (2 : ℝ) ^ n * ehrenfestKernel n (pOfTime t) (i + 1) j)
          = ((n.choose (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ n *
              ehrenfestKernel n (pOfTime t) (i + 1) j := by ring
        _ = ((n.choose i : ℝ) * ((n - i : ℕ) : ℝ)) / (2 : ℝ) ^ n *
              ehrenfestKernel n (pOfTime t) (i + 1) j := by rw [hcast]
        _ = (n.choose i : ℝ) / (2 : ℝ) ^ n *
              (((n - i : ℕ) : ℝ) * ehrenfestKernel n (pOfTime t) (i + 1) j) := by ring
    · rw [if_neg hin, if_neg hin]; ring
  rw [hprev, hnext]
  field_simp

/-! ### Exact retained Ehrenfest information fraction `R_n(nt)` -/

/-- Exact retained Fisher information fraction `R_n(nt)` of the stationary symmetric
Ehrenfest endpoint experiment (Proposition 4.1, Eqs. `eq:exactFI` and `eq:missing`):
`R_n(nt) = (t / n) ∑_{i,j} (∂_t f_{(i,j)}(t))^2 / f_{(i,j)}(t)`. -/
def ehrenfestRetained (n : ℕ) (t : ℝ) : ℝ :=
  (t / (n : ℝ)) * ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
    (deriv (fun x => cellMass n (pOfTime x) i j) t) ^ 2 / cellMass n (pOfTime t) i j

/-- Proposition 4.1 / Eq. `eq:residual-latent-score`:
`λ R_n(λ) = γ^2 𝔼[(𝔼[X | N_0, N_Δ])^2]` for every `n ≥ 1` and `t > 0` (`λ = n t`). -/
theorem ehrenfest_score_identity {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    (n : ℝ) * t * ehrenfestRetained n t =
      gammaOfTime t ^ 2 * condSqNorm n (pOfTime t) (XVal (pOfTime t)) := by
  unfold ehrenfestRetained condSqNorm gammaOfTime
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hderiv : ∀ i j : ℕ,
      deriv (fun x => cellMass n (pOfTime x) i j) t =
        (rOfP (pOfTime t) / wOfP (pOfTime t)) * cellSum n (pOfTime t) i j (XVal (pOfTime t)) :=
    fun i j => (hasDerivAt_cellMass_time n i j ht).deriv
  have hterm : ∀ i j : ℕ,
      (deriv (fun x => cellMass n (pOfTime x) i j) t) ^ 2 / cellMass n (pOfTime t) i j =
        (rOfP (pOfTime t) / wOfP (pOfTime t)) ^ 2 *
          ((cellSum n (pOfTime t) i j (XVal (pOfTime t))) ^ 2 / cellMass n (pOfTime t) i j) := by
    intro i j
    rw [hderiv i j]
    ring
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hterm i j))]
  simp only [← Finset.mul_sum]
  field_simp

/-- Global conditional Jensen inequality `𝔼[(𝔼[F | Y])^2] ≤ 𝔼[F^2]`. -/
theorem condSqNorm_le_configExp_sq (n : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (F : Config n → ℝ) :
    condSqNorm n p F ≤ configExp n p (fun ω => F ω ^ 2) := by
  rw [configExp_eq_sum_cellSum]
  unfold condSqNorm cellSum cellMass
  apply Finset.sum_le_sum; intro i _
  apply Finset.sum_le_sum; intro j _
  exact sq_sum_div_le_sum_sq (cellSet n i j) (configWeight n p) F
    (fun ω _ => le_of_lt (configWeight_pos hp0 hp1 ω))

lemma condSqNorm_nonneg (n : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (F : Config n → ℝ) :
    0 ≤ condSqNorm n p F := by
  unfold condSqNorm
  apply Finset.sum_nonneg; intro i hi
  apply Finset.sum_nonneg; intro j hj
  have hmass : 0 < cellMass n p i j :=
    cellMass_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
      (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hp0 hp1
  exact div_nonneg (sq_nonneg _) (le_of_lt hmass)

/-! ### Exact posterior recurrence via global combinatorial involution -/

/-- Global involution on `Config n × Fin n × Fin n`: when particle `c₁` is `(0 → 0)`
and `c₂` is `(1 → 1)`, swap their final states to `(0 → 1)` and `(1 → 0)`, and vice versa. -/
def swapTriple {n : ℕ} (x : Config n × Fin n × Fin n) : Config n × Fin n × Fin n :=
  let ω := x.1
  let c₁ := x.2.1
  let c₂ := x.2.2
  if ω c₁ = (false, false) ∧ ω c₂ = (true, true) then
    (Function.update (Function.update ω c₁ (false, true)) c₂ (true, false), c₁, c₂)
  else if ω c₁ = (false, true) ∧ ω c₂ = (true, false) then
    (Function.update (Function.update ω c₁ (false, false)) c₂ (true, true), c₁, c₂)
  else
    x

private lemma swapTriple_involutive {n : ℕ} :
    Function.Involutive (swapTriple (n := n)) := by
  rintro ⟨ω, c₁, c₂⟩
  unfold swapTriple
  by_cases h1 : ω c₁ = (false, false) ∧ ω c₂ = (true, true)
  · have hne : c₁ ≠ c₂ := fun hc => by rw [hc, h1.2] at h1; simp at h1
    rw [if_pos h1]
    dsimp only
    have hu1 : Function.update (Function.update ω c₁ (false, true)) c₂ (true, false) c₁ =
        (false, true) := by simp [hne]
    have hu2 : Function.update (Function.update ω c₁ (false, true)) c₂ (true, false) c₂ =
        (true, false) := by simp
    have hnot : ¬ (Function.update (Function.update ω c₁ (false, true)) c₂ (true, false) c₁ =
        (false, false) ∧
        Function.update (Function.update ω c₁ (false, true)) c₂ (true, false) c₂ = (true, true)) := by
      rw [hu1]; simp
    rw [if_neg hnot, if_pos ⟨hu1, hu2⟩]
    refine Prod.ext ?_ rfl
    funext k
    by_cases hk2 : k = c₂
    · subst hk2; simp [h1.2]
    · by_cases hk1 : k = c₁
      · subst hk1; simp [hk2, h1.1]
      · simp [hk1, hk2]
  · rw [if_neg h1]
    by_cases h2 : ω c₁ = (false, true) ∧ ω c₂ = (true, false)
    · have hne : c₁ ≠ c₂ := fun hc => by rw [hc, h2.2] at h2; simp at h2
      rw [if_pos h2]
      dsimp only
      have hu1 : Function.update (Function.update ω c₁ (false, false)) c₂ (true, true) c₁ =
          (false, false) := by simp [hne]
      have hu2 : Function.update (Function.update ω c₁ (false, false)) c₂ (true, true) c₂ =
          (true, true) := by simp
      rw [if_pos ⟨hu1, hu2⟩]
      refine Prod.ext ?_ rfl
      funext k
      by_cases hk2 : k = c₂
      · subst hk2; simp [h2.2]
      · by_cases hk1 : k = c₁
        · subst hk1; simp [hk2, h2.1]
        · simp [hk1, hk2]
    · rw [if_neg h2, if_neg h1, if_neg h2]

private lemma swap_preserves_counts {n : ℕ} {ω : Config n} {c₁ c₂ : Fin n}
    (h1 : ω c₁ = (false, false)) (h2 : ω c₂ = (true, true)) :
    let ω' := Function.update (Function.update ω c₁ (false, true)) c₂ (true, false)
    N0 ω' = N0 ω ∧ N1 ω' = N1 ω ∧ MCount ω' = MCount ω + 2 := by
  have hne : c₁ ≠ c₂ := fun hc => by rw [hc, h2] at h1; simp at h1
  intro ω'
  have hN0 : N0 ω' = N0 ω := by
    unfold N0; congr 1; ext k
    dsimp [ω']
    by_cases hk2 : k = c₂
    · subst hk2; simp [h2]
    · by_cases hk1 : k = c₁
      · subst hk1; simp [hk2, h1]
      · simp [hk1, hk2]
  have hN1 : N1 ω' = N1 ω := by
    unfold N1
    let S := Finset.univ.filter fun k : Fin n => (ω k).2 = true
    let S' := Finset.univ.filter fun k : Fin n => (ω' k).2 = true
    have hc2S : c₂ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [h2]⟩
    have hc1S : c₁ ∉ S := by simp [S, h1]
    have hS'_eq : S' = insert c₁ (S.erase c₂) := by
      ext k
      simp only [S', S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_erase, ω']
      by_cases hk2 : k = c₂
      · subst hk2; simp [hne.symm]
      · by_cases hk1 : k = c₁
        · subst hk1; simp [hk2]
        · simp [hk1, hk2]
    change S'.card = S.card
    have hcard_ins : ∀ (t : Finset (Fin n)) (a : Fin n), a ∉ t → (insert a t).card = t.card + 1 := by
      intro t a hat
      have hu : insert a t = t ∪ {a} := by ext x; simp [or_comm]
      have hd : Disjoint t {a} := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        rw [Finset.mem_singleton] at hx2; exact hat (hx2 ▸ hx1)
      rw [hu, Finset.card_union_of_disjoint hd, Finset.card_singleton]
    rw [hS'_eq, hcard_ins (S.erase c₂) c₁ (by
      intro hc; exact hc1S (Finset.mem_of_mem_erase hc)), Finset.card_erase_add_one hc2S]
  have hM : MCount ω' = MCount ω + 2 := by
    unfold MCount
    let S := Finset.univ.filter fun k : Fin n => (ω k).1 ≠ (ω k).2
    let S' := Finset.univ.filter fun k : Fin n => (ω' k).1 ≠ (ω' k).2
    have hc1not : c₁ ∉ S := by simp [S, h1]
    have hc2not : c₂ ∉ S := by simp [S, h2]
    have hS'_eq : S' = insert c₁ (insert c₂ S) := by
      ext k
      simp only [S', S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, ω']
      by_cases hk2 : k = c₂
      · subst hk2; simp
      · by_cases hk1 : k = c₁
        · subst hk1; simp [hk2]
        · simp [hk1, hk2]
    change S'.card = S.card + 2
    have hcard_ins : ∀ (t : Finset (Fin n)) (a : Fin n), a ∉ t → (insert a t).card = t.card + 1 := by
      intro t a hat
      have hu : insert a t = t ∪ {a} := by ext x; simp [or_comm]
      have hd : Disjoint t {a} := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        rw [Finset.mem_singleton] at hx2; exact hat (hx2 ▸ hx1)
      rw [hu, Finset.card_union_of_disjoint hd, Finset.card_singleton]
    rw [hS'_eq, hcard_ins (insert c₂ S) c₁ (by simp [hne, hc1not]), hcard_ins S c₂ hc2not]
  exact ⟨hN0, hN1, hM⟩

private lemma swap_weight_ratio {n : ℕ} (p : ℝ) {ω : Config n} {c₁ c₂ : Fin n}
    (h1 : ω c₁ = (false, false)) (h2 : ω c₂ = (true, true)) :
    let ω' := Function.update (Function.update ω c₁ (false, true)) c₂ (true, false)
    configWeight n p ω' * (1 - p) ^ 2 = configWeight n p ω * p ^ 2 := by
  have hne : c₁ ≠ c₂ := fun hc => by rw [hc, h2] at h1; simp at h1
  intro ω'
  unfold configWeight
  have hprod : ∀ f : Fin n → ℝ,
      ∏ k : Fin n, f k = f c₁ * (f c₂ * ∏ k ∈ (Finset.univ.erase c₁).erase c₂, f k) := by
    intro f
    rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ c₁)]
    congr 1
    rw [← Finset.mul_prod_erase (Finset.univ.erase c₁) f
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ c₂⟩)]
  rw [hprod (fun k => particleWeight p (ω' k)), hprod (fun k => particleWeight p (ω k))]
  have hrest :
      ∏ k ∈ (Finset.univ.erase c₁).erase c₂, particleWeight p (ω' k) =
      ∏ k ∈ (Finset.univ.erase c₁).erase c₂, particleWeight p (ω k) := by
    apply Finset.prod_congr rfl
    intro k hk
    have hk2 : k ≠ c₂ := (Finset.mem_erase.mp hk).1
    have hk1 : k ≠ c₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    dsimp [ω']; simp [hk1, hk2]
  rw [hrest]
  have ha1 : particleWeight p (ω' c₁) = p / 2 := by dsimp [ω', particleWeight]; simp [hne]
  have ha2 : particleWeight p (ω' c₂) = p / 2 := by dsimp [ω', particleWeight]; simp
  have hb1 : particleWeight p (ω c₁) = (1 - p) / 2 := by simp [particleWeight, h1]
  have hb2 : particleWeight p (ω c₂) = (1 - p) / 2 := by simp [particleWeight, h2]
  rw [ha1, ha2, hb1, hb2]
  ring

/-- Exact posterior recurrence on every endpoint cell `(i, j)` (Appendices E–F,
Eq. `eq:gaussian-control-identity`): for every `f : ℝ → ℝ`,
`∑_{ω ∈ cell(i,j)} W(p, ω) T_f(ω) = 0`. -/
theorem posterior_recurrence (n : ℕ) (p : ℝ) (i j : ℕ) (f : ℝ → ℝ) :
    cellSum n p i j (TfVal p f) = 0 := by
  have hα : cellSum n p i j (fun ω => alphaVal p ω * f ((MCount ω : ℝ) + 2)) =
      ∑ x : Config n × Fin n × Fin n,
        if N0 x.1 = i ∧ N1 x.1 = j ∧ x.1 x.2.1 = (false, false) ∧ x.1 x.2.2 = (true, true)
        then 4 * configWeight n p x.1 * p ^ 2 * f ((MCount x.1 : ℝ) + 2) else 0 := by
    rw [Fintype.sum_prod_type]
    unfold cellSum cellSet
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro ω _
    rw [Fintype.sum_prod_type]
    dsimp only
    by_cases hc : N0 ω = i ∧ N1 ω = j
    · rw [if_pos hc, alphaVal_eq_four_k1_k2 p ω]
      have hinner :
          (∑ c₁ : Fin n, ∑ c₂ : Fin n,
            if N0 ω = i ∧ N1 ω = j ∧ ω c₁ = (false, false) ∧ ω c₂ = (true, true)
            then 4 * configWeight n p ω * p ^ 2 * f ((MCount ω : ℝ) + 2) else 0) =
          ((k1 ω : ℝ) * (k2 ω : ℝ)) * (4 * configWeight n p ω * p ^ 2 * f ((MCount ω : ℝ) + 2)) := by
        have h1 : ∀ c₁ : Fin n,
            (∑ c₂ : Fin n,
              if N0 ω = i ∧ N1 ω = j ∧ ω c₁ = (false, false) ∧ ω c₂ = (true, true)
              then 4 * configWeight n p ω * p ^ 2 * f ((MCount ω : ℝ) + 2) else 0) =
            if ω c₁ = (false, false) then
              (k2 ω : ℝ) * (4 * configWeight n p ω * p ^ 2 * f ((MCount ω : ℝ) + 2))
            else 0 := by
          intro c₁
          by_cases h1c : ω c₁ = (false, false)
          · rw [if_pos h1c]
            have hrew : ∀ c₂ : Fin n,
                (if N0 ω = i ∧ N1 ω = j ∧ ω c₁ = (false, false) ∧ ω c₂ = (true, true)
                  then 4 * configWeight n p ω * p ^ 2 * f ((MCount ω : ℝ) + 2) else 0) =
                if ω c₂ = (true, true)
                  then 4 * configWeight n p ω * p ^ 2 * f ((MCount ω : ℝ) + 2) else 0 := by
              intro c₂; simp [hc, h1c]
            rw [Finset.sum_congr rfl (fun c₂ _ => hrew c₂), ← Finset.sum_filter,
              Finset.sum_const, nsmul_eq_mul]
            rfl
          · rw [if_neg h1c]
            apply Finset.sum_eq_zero; intro c₂ _; simp [h1c]
        rw [Finset.sum_congr rfl (fun c₁ _ => h1 c₁), ← Finset.sum_filter,
          Finset.sum_const, nsmul_eq_mul]
        unfold k1; ring
      rw [hinner]
      ring
    · rw [if_neg hc]
      symm
      apply Finset.sum_eq_zero; intro c₁ _
      apply Finset.sum_eq_zero; intro c₂ _
      rw [if_neg]; intro h; exact hc ⟨h.1, h.2.1⟩
  have hβ : cellSum n p i j (fun ω => betaVal p ω * f (MCount ω)) =
      ∑ x : Config n × Fin n × Fin n,
        if N0 x.1 = i ∧ N1 x.1 = j ∧ x.1 x.2.1 = (false, true) ∧ x.1 x.2.2 = (true, false)
        then 4 * configWeight n p x.1 * sOfP p ^ 2 * f (MCount x.1) else 0 := by
    rw [Fintype.sum_prod_type]
    unfold cellSum cellSet
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro ω _
    rw [Fintype.sum_prod_type]
    dsimp only
    by_cases hc : N0 ω = i ∧ N1 ω = j
    · rw [if_pos hc, betaVal_eq_four_k3_k4 p ω]
      have hinner :
          (∑ c₁ : Fin n, ∑ c₂ : Fin n,
            if N0 ω = i ∧ N1 ω = j ∧ ω c₁ = (false, true) ∧ ω c₂ = (true, false)
            then 4 * configWeight n p ω * sOfP p ^ 2 * f (MCount ω) else 0) =
          ((k3 ω : ℝ) * (k4 ω : ℝ)) * (4 * configWeight n p ω * sOfP p ^ 2 * f (MCount ω)) := by
        have h1 : ∀ c₁ : Fin n,
            (∑ c₂ : Fin n,
              if N0 ω = i ∧ N1 ω = j ∧ ω c₁ = (false, true) ∧ ω c₂ = (true, false)
              then 4 * configWeight n p ω * sOfP p ^ 2 * f (MCount ω) else 0) =
            if ω c₁ = (false, true) then
              (k4 ω : ℝ) * (4 * configWeight n p ω * sOfP p ^ 2 * f (MCount ω))
            else 0 := by
          intro c₁
          by_cases h1c : ω c₁ = (false, true)
          · rw [if_pos h1c]
            have hrew : ∀ c₂ : Fin n,
                (if N0 ω = i ∧ N1 ω = j ∧ ω c₁ = (false, true) ∧ ω c₂ = (true, false)
                  then 4 * configWeight n p ω * sOfP p ^ 2 * f (MCount ω) else 0) =
                if ω c₂ = (true, false)
                  then 4 * configWeight n p ω * sOfP p ^ 2 * f (MCount ω) else 0 := by
              intro c₂; simp [hc, h1c]
            rw [Finset.sum_congr rfl (fun c₂ _ => hrew c₂), ← Finset.sum_filter,
              Finset.sum_const, nsmul_eq_mul]
            rfl
          · rw [if_neg h1c]
            apply Finset.sum_eq_zero; intro c₂ _; simp [h1c]
        rw [Finset.sum_congr rfl (fun c₁ _ => h1 c₁), ← Finset.sum_filter,
          Finset.sum_const, nsmul_eq_mul]
        unfold k3; ring
      rw [hinner]
      ring
    · rw [if_neg hc]
      symm
      apply Finset.sum_eq_zero; intro c₁ _
      apply Finset.sum_eq_zero; intro c₂ _
      rw [if_neg]; intro h; exact hc ⟨h.1, h.2.1⟩
  have heq : cellSum n p i j (fun ω => alphaVal p ω * f ((MCount ω : ℝ) + 2)) =
      cellSum n p i j (fun ω => betaVal p ω * f (MCount ω)) := by
    rw [hα, hβ]
    let perm : Equiv.Perm (Config n × Fin n × Fin n) :=
      { toFun := swapTriple
        invFun := swapTriple
        left_inv := swapTriple_involutive
        right_inv := swapTriple_involutive }
    refine Fintype.sum_equiv perm _ _ ?_
    rintro ⟨ω, c₁, c₂⟩
    change (if N0 ω = i ∧ N1 ω = j ∧ ω c₁ = (false, false) ∧ ω c₂ = (true, true)
      then 4 * configWeight n p ω * p ^ 2 * f ((MCount ω : ℝ) + 2) else 0) =
      let y := swapTriple (ω, c₁, c₂)
      if N0 y.1 = i ∧ N1 y.1 = j ∧ y.1 y.2.1 = (false, true) ∧ y.1 y.2.2 = (true, false)
      then 4 * configWeight n p y.1 * sOfP p ^ 2 * f (MCount y.1) else 0
    by_cases h1 : ω c₁ = (false, false) ∧ ω c₂ = (true, true)
    · have hne : c₁ ≠ c₂ := fun hc => by rw [hc, h1.2] at h1; simp at h1
      have hy : swapTriple (ω, c₁, c₂) =
          (Function.update (Function.update ω c₁ (false, true)) c₂ (true, false), c₁, c₂) := by
        unfold swapTriple; rw [if_pos h1]
      dsimp only
      rw [hy]
      have hcounts := swap_preserves_counts h1.1 h1.2
      have hwt := swap_weight_ratio p h1.1 h1.2
      have hu1 : Function.update (Function.update ω c₁ (false, true)) c₂ (true, false) c₁ =
          (false, true) := by simp [hne]
      have hu2 : Function.update (Function.update ω c₁ (false, true)) c₂ (true, false) c₂ =
          (true, false) := by simp
      simp only [h1.1, h1.2, hu1, hu2, true_and, and_true, hcounts.1, hcounts.2.1]
      by_cases hij : N0 ω = i ∧ N1 ω = j
      · rw [if_pos hij, if_pos hij]
        have hMcast : ((MCount (Function.update (Function.update ω c₁ (false, true)) c₂ (true, false)) : ℕ) : ℝ) =
            (MCount ω : ℝ) + 2 := by
          rw [hcounts.2.2]; push_cast; ring
        rw [hMcast]
        unfold sOfP
        calc 4 * configWeight n p ω * p ^ 2 * f ((MCount ω : ℝ) + 2)
            = 4 * (configWeight n p ω * p ^ 2) * f ((MCount ω : ℝ) + 2) := by ring
          _ = 4 * (configWeight n p (Function.update (Function.update ω c₁ (false, true)) c₂ (true, false)) *
                (1 - p) ^ 2) * f ((MCount ω : ℝ) + 2) := by rw [← hwt]
          _ = 4 * configWeight n p (Function.update (Function.update ω c₁ (false, true)) c₂ (true, false)) *
                (1 - p) ^ 2 * f ((MCount ω : ℝ) + 2) := by ring
      · rw [if_neg hij, if_neg hij]
    · rw [if_neg (fun hc => h1 hc.2.2)]
      dsimp only
      by_cases h2 : ω c₁ = (false, true) ∧ ω c₂ = (true, false)
      · have hne : c₁ ≠ c₂ := fun hc => by rw [hc, h2.2] at h2; simp at h2
        have hy : swapTriple (ω, c₁, c₂) =
            (Function.update (Function.update ω c₁ (false, false)) c₂ (true, true), c₁, c₂) := by
          unfold swapTriple; rw [if_neg h1, if_pos h2]
        rw [hy]
        have hu1 : Function.update (Function.update ω c₁ (false, false)) c₂ (true, true) c₁ =
            (false, false) := by simp [hne]
        rw [if_neg]
        intro hc; dsimp only at hc; rw [hu1] at hc; simp at hc
      · have hy : swapTriple (ω, c₁, c₂) = (ω, c₁, c₂) := by
          unfold swapTriple; rw [if_neg h1, if_neg h2]
        rw [hy, if_neg (fun hc => h2 hc.2.2)]
  unfold TfVal cellSum at heq ⊢
  have hsub :
      ∑ ω ∈ cellSet n i j, configWeight n p ω *
        (alphaVal p ω * f ((MCount ω : ℝ) + 2) - betaVal p ω * f (MCount ω)) =
      (∑ ω ∈ cellSet n i j, configWeight n p ω * (alphaVal p ω * f ((MCount ω : ℝ) + 2))) -
      (∑ ω ∈ cellSet n i j, configWeight n p ω * (betaVal p ω * f (MCount ω))) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro ω _; ring
  rw [hsub, heq, sub_self]

/-- Exact parity cell identity `d * cellSum X = cellSum L - r * cellSum H_2`
(Eq. `eq:residual-parity-identity`). -/
theorem parity_cell_identity (n : ℕ) (p : ℝ) (i j : ℕ) :
    dOfNP n p * cellSum n p i j (XVal p) =
      cellSum n p i j (LVal p) - rOfP p * cellSum n p i j (H2Val p) := by
  have h0 : cellSum n p i j (T0Val p) = 0 := posterior_recurrence n p i j (fun _ => 1)
  have hexp : cellSum n p i j (T0Val p) =
      cellSum n p i j (LVal p) - dOfNP n p * cellSum n p i j (XVal p) -
        rOfP p * cellSum n p i j (H2Val p) := by
    unfold cellSum
    have hterm : ∀ ω ∈ cellSet n i j,
        configWeight n p ω * T0Val p ω =
          configWeight n p ω * LVal p ω -
          dOfNP n p * (configWeight n p ω * XVal p ω) -
          rOfP p * (configWeight n p ω * H2Val p ω) := by
      intro ω _; rw [T0Val_eq_L_sub p ω]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
  linarith

/-- Exact residual control cell identity `cellSum Z = e * cellSum H_2`
(Eq. `eq:residual-differentiated-identity`), proved directly from `Z - e H_2 = r T_0 + T_1`. -/
theorem residual_control_cell_identity (n : ℕ) (p : ℝ) (i j : ℕ) :
    cellSum n p i j (ZVal p) = eOfNP n p * cellSum n p i j (H2Val p) := by
  have h0 : cellSum n p i j (T0Val p) = 0 := posterior_recurrence n p i j (fun _ => 1)
  have h1 : cellSum n p i j (T1Val p) = 0 :=
    posterior_recurrence n p i j (fun m => (m - (n : ℝ) * p) - 1)
  have hexp : cellSum n p i j (ZVal p) - eOfNP n p * cellSum n p i j (H2Val p) =
      rOfP p * cellSum n p i j (T0Val p) + cellSum n p i j (T1Val p) := by
    unfold cellSum
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ω _
    have hid := ZVal_sub_e_H2_eq p ω
    calc configWeight n p ω * ZVal p ω - eOfNP n p * (configWeight n p ω * H2Val p ω)
        = configWeight n p ω * (ZVal p ω - eOfNP n p * H2Val p ω) := by ring
      _ = configWeight n p ω * (rOfP p * T0Val p ω + T1Val p ω) := by rw [hid]
      _ = rOfP p * (configWeight n p ω * T0Val p ω) + configWeight n p ω * T1Val p ω := by ring
  rw [h0, h1] at hexp
  linarith

end SampledClock

end
