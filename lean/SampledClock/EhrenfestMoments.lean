import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import SampledClock.Basic
import SampledClock.EhrenfestModel

/-!
# Exact Moments, Quadratic Projection, and Gram Matrix of the Ehrenfest Chain

Formalization of the exact finite-population moment calculations in Appendices D, E,
and F (`finite_certificate_proofs.tex`, `finite_residual_proof.tex`,
`finite_gaussian_proof.tex`):
- Factorization `configExp_eq_binExp_radExp` of expectations on `Config n` into an
  outer binomial expectation `binExp` over flip indicators `b : Fin n → Bool` and an
  inner Rademacher expectation `radExp` over uniform signs `σ : Fin n → Bool`.
- Exact Rademacher moments through degree four and central binomial moments
  `𝔼[X^0], …, 𝔼[X^8]` proved by induction on `n`.
- Exact second and fourth moments of `A` and `D`, covariance matrix `Γ` of
  `(W_1, W_2)`, `det Γ = 2 n^2 w (n - 1) d`, and `vᵀ Γ⁻¹ v / (nt) = B_n(t)`
  (Eqs. `eq:finite-quadratic-covariance`–`eq:finite-projection-bound`).
- Exact orthogonal decomposition `orthogonal_decomposition_Rn` (Eqs.
  `eq:finite-projection-residual` and `eq:residual-orthogonal-decomposition`):
  `n t R_n(nt) = n t B_n(t) + (γ^2 r^2 / d^2) 𝔼[Ĥ_2^2]`.
- Exact 3-control cross-vector `v_0, v_1, v_2` and Gram matrix `G_{00}, …, G_{22}`
  (Eqs. `eq:gaussian-cross-vector`–`eq:gaussian-gram`) and residual polynomial
  second moment `𝔼[Z^2] = 𝒱_n(p)` (Eq. `eq:residual-V`).

Author: Samuil Petkov.
-/

noncomputable section

namespace SampledClock

open scoped Classical


/-! ### Factorization of `configExp` into `binExp` and `radExp` -/

/-- Product Bernoulli weight `∏_k p^{b_k} (1 - p)^{1 - b_k}` on `Fin n → Bool`. -/
def binWeight (n : ℕ) (p : ℝ) (b : Fin n → Bool) : ℝ :=
  ∏ k : Fin n, if b k then p else 1 - p

/-- Expectation over `n` independent `Bernoulli(p)` flip indicators. -/
def binExp (n : ℕ) (p : ℝ) (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ b : Fin n → Bool, binWeight n p b * f b

/-- Expectation over `n` independent uniform signs `σ : Fin n → Bool`. -/
def radExp (n : ℕ) (g : (Fin n → Bool) → ℝ) : ℝ :=
  ((1 : ℝ) / (2 : ℝ) ^ n) * ∑ σ : Fin n → Bool, g σ

/-- Map a pair `(b, σ)` of flip indicators and uniform signs to an endpoint configuration. -/
def toConfig {n : ℕ} (b σ : Fin n → Bool) : Config n :=
  fun k => (if b k then !σ k else σ k, σ k)

/-- Inverse map extracting `(b, σ)` from an endpoint configuration `ω`. -/
def fromConfig {n : ℕ} (ω : Config n) : (Fin n → Bool) × (Fin n → Bool) :=
  (fun k => (ω k).1 != (ω k).2, fun k => (ω k).2)

/-- Bijection between `(Fin n → Bool) × (Fin n → Bool)` and `Config n`. -/
def configEquiv (n : ℕ) : (Fin n → Bool) × (Fin n → Bool) ≃ Config n where
  toFun p := toConfig p.1 p.2
  invFun := fromConfig
  left_inv p := by
    rcases p with ⟨b, σ⟩
    apply Prod.ext
    · funext k
      dsimp only [fromConfig, toConfig]
      cases b k <;> cases σ k <;> rfl
    · funext k; rfl
  right_inv ω := by
    funext k
    dsimp only [fromConfig, toConfig]
    have h : ∀ a c : Bool, (if (a != c) = true then !c else c, c) = (a, c) := by
      intro a c; cases a <;> cases c <;> simp
    exact h (ω k).1 (ω k).2

lemma configWeight_toConfig (n : ℕ) (p : ℝ) (b σ : Fin n → Bool) :
    configWeight n p (toConfig b σ) = binWeight n p b * ((1 : ℝ) / (2 : ℝ) ^ n) := by
  unfold configWeight binWeight
  have hterm : ∀ k : Fin n,
      particleWeight p (toConfig b σ k) = (if b k then p else 1 - p) * ((1 : ℝ) / 2) := by
    intro k
    unfold particleWeight toConfig
    cases b k <;> cases σ k <;> simp <;> ring
  have hprod : ∏ k : Fin n, particleWeight p (toConfig b σ k) =
      ∏ k : Fin n, ((if b k then p else 1 - p) * ((1 : ℝ) / 2)) :=
    Finset.prod_congr rfl (fun k _ => hterm k)
  rw [hprod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [one_div_pow]

/-- Exact factorization `configExp n p F = binExp n p (fun b => radExp n (fun σ => F (toConfig b σ)))`. -/
theorem configExp_eq_binExp_radExp (n : ℕ) (p : ℝ) (F : Config n → ℝ) :
    configExp n p F = binExp n p (fun b => radExp n (fun σ => F (toConfig b σ))) := by
  unfold configExp binExp radExp
  rw [← Fintype.sum_equiv (configEquiv n)
    (fun q => configWeight n p (toConfig q.1 q.2) * F (toConfig q.1 q.2))
    (fun ω => configWeight n p ω * F ω)
    (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  dsimp only
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [configWeight_toConfig n p b σ]
  ring

/-! ### Representation of `M, X, A, D` in `(b, σ)` coordinates -/

/-- Number of flipped particles `∑_k 1_{b_k = true}`. -/
def flipCount {n : ℕ} (b : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun k : Fin n => b k = true).card

/-- Centered flip count `X(b) = flipCount b - n p`. -/
def binX (n : ℕ) (p : ℝ) (b : Fin n → Bool) : ℝ :=
  (flipCount b : ℝ) - (n : ℝ) * p

/-- Single Rademacher sign `±1`. -/
def radSign (c : Bool) : ℝ := if c then 1 else -1

/-- Sum of independent Rademacher signs over a subset `S ⊆ Fin n`. -/
def radSum {n : ℕ} (S : Finset (Fin n)) (σ : Fin n → Bool) : ℝ :=
  ∑ k ∈ S, radSign (σ k)

lemma MCount_toConfig {n : ℕ} (b σ : Fin n → Bool) :
    MCount (toConfig b σ) = flipCount b := by
  unfold MCount flipCount toConfig
  congr 1; ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  cases b k <;> cases σ k <;> simp

lemma XVal_toConfig {n : ℕ} (p : ℝ) (b σ : Fin n → Bool) :
    XVal p (toConfig b σ) = binX n p b := by
  unfold XVal binX
  rw [MCount_toConfig]

lemma AVal_toConfig {n : ℕ} (b σ : Fin n → Bool) :
    AVal (toConfig b σ) = radSum (Finset.univ.filter fun k : Fin n => b k = false) σ := by
  rw [AVal_eq_k2_sub_k1]
  unfold k2 k1 radSum toConfig
  have hk2 : (Finset.univ.filter fun k : Fin n =>
      ((if b k then !σ k else σ k), σ k) = (true, true)) =
      Finset.univ.filter fun k : Fin n => b k = false ∧ σ k = true := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
    cases b k <;> cases σ k <;> simp
  have hk1 : (Finset.univ.filter fun k : Fin n =>
      ((if b k then !σ k else σ k), σ k) = (false, false)) =
      Finset.univ.filter fun k : Fin n => b k = false ∧ σ k = false := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
    cases b k <;> cases σ k <;> simp
  rw [hk2, hk1]
  have hsum : ∑ k ∈ Finset.univ.filter (fun k : Fin n => b k = false), radSign (σ k) =
      (∑ k ∈ Finset.univ.filter (fun k : Fin n => b k = false), if σ k = true then (1 : ℝ) else 0) -
      (∑ k ∈ Finset.univ.filter (fun k : Fin n => b k = false), if σ k = false then (1 : ℝ) else 0) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    unfold radSign; cases σ k <;> simp
  rw [hsum, ← Finset.sum_filter, ← Finset.sum_filter]
  simp only [Finset.filter_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

lemma DVal_toConfig {n : ℕ} (b σ : Fin n → Bool) :
    DVal (toConfig b σ) = radSum (Finset.univ.filter fun k : Fin n => b k = true) σ := by
  rw [DVal_eq_k3_sub_k4]
  unfold k3 k4 radSum toConfig
  have hk3 : (Finset.univ.filter fun k : Fin n =>
      ((if b k then !σ k else σ k), σ k) = (false, true)) =
      Finset.univ.filter fun k : Fin n => b k = true ∧ σ k = true := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
    cases b k <;> cases σ k <;> simp
  have hk4 : (Finset.univ.filter fun k : Fin n =>
      ((if b k then !σ k else σ k), σ k) = (true, false)) =
      Finset.univ.filter fun k : Fin n => b k = true ∧ σ k = false := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
    cases b k <;> cases σ k <;> simp
  rw [hk3, hk4]
  have hsum : ∑ k ∈ Finset.univ.filter (fun k : Fin n => b k = true), radSign (σ k) =
      (∑ k ∈ Finset.univ.filter (fun k : Fin n => b k = true), if σ k = true then (1 : ℝ) else 0) -
      (∑ k ∈ Finset.univ.filter (fun k : Fin n => b k = true), if σ k = false then (1 : ℝ) else 0) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    unfold radSign; cases σ k <;> simp
  rw [hsum, ← Finset.sum_filter, ← Finset.sum_filter]
  simp only [Finset.filter_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-! ### Exact Rademacher moments -/

lemma radSign_sq (c : Bool) : radSign c ^ 2 = 1 := by
  cases c <;> simp [radSign]

lemma radSign_not (c : Bool) : radSign (!c) = -radSign c := by
  cases c <;> simp [radSign]

lemma radExp_const (n : ℕ) (c : ℝ) : radExp n (fun _ => c) = c := by
  unfold radExp
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  simp only [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp

lemma radExp_add (n : ℕ) (f g : (Fin n → Bool) → ℝ) :
    radExp n (fun σ => f σ + g σ) = radExp n f + radExp n g := by
  unfold radExp
  rw [Finset.sum_add_distrib, mul_add]

lemma radExp_const_mul (n : ℕ) (c : ℝ) (f : (Fin n → Bool) → ℝ) :
    radExp n (fun σ => c * f σ) = c * radExp n f := by
  unfold radExp
  rw [← Finset.mul_sum]
  ring

lemma radExp_congr {n : ℕ} {f g : (Fin n → Bool) → ℝ} (h : ∀ σ, f σ = g σ) :
    radExp n f = radExp n g := by
  unfold radExp
  congr 1
  exact Finset.sum_congr rfl (fun σ _ => h σ)

/-- Sign-flip symmetry: if `g` does not depend on coordinate `a`, then `𝔼[radSign (σ a) * g σ] = 0`. -/
lemma radExp_sign_mul_indep {n : ℕ} (a : Fin n) (g : (Fin n → Bool) → ℝ)
    (hg : ∀ σ : Fin n → Bool, g (Function.update σ a (!σ a)) = g σ) :
    radExp n (fun σ => radSign (σ a) * g σ) = 0 := by
  let inv : Equiv.Perm (Fin n → Bool) :=
    { toFun := fun σ => Function.update σ a (!σ a)
      invFun := fun σ => Function.update σ a (!σ a)
      left_inv := fun σ => by ext k; by_cases h : k = a <;> simp [h]
      right_inv := fun σ => by ext k; by_cases h : k = a <;> simp [h] }
  have hneg : ∑ σ : Fin n → Bool, radSign (σ a) * g σ =
      -(∑ σ : Fin n → Bool, radSign (σ a) * g σ) := by
    rw [← Finset.sum_neg_distrib]
    exact Fintype.sum_equiv inv _ _ (fun σ => by
      change radSign (σ a) * g σ = -(radSign (Function.update σ a (!σ a) a) * g (Function.update σ a (!σ a)))
      simp [hg σ, radSign_not])
  have hzero : ∑ σ : Fin n → Bool, radSign (σ a) * g σ = 0 := by linarith
  unfold radExp
  dsimp only
  rw [hzero, mul_zero]

lemma radSum_update_of_not_mem {n : ℕ} {S : Finset (Fin n)} {a : Fin n} (ha : a ∉ S)
    (σ : Fin n → Bool) (v : Bool) :
    radSum S (Function.update σ a v) = radSum S σ := by
  unfold radSum
  apply Finset.sum_congr rfl
  intro k hk
  have hka : k ≠ a := fun h => ha (h ▸ hk)
  simp [hka]

lemma radExp_sq {n : ℕ} (S : Finset (Fin n)) :
    radExp n (fun σ => radSum S σ ^ 2) = (S.card : ℝ) := by
  induction S using Finset.induction_on with
  | empty =>
    have h0 : ∀ σ, radSum (∅ : Finset (Fin n)) σ ^ 2 = 0 := by intro σ; simp [radSum]
    rw [radExp_congr h0, radExp_const, Finset.card_empty, Nat.cast_zero]
  | @insert a S ha ih =>
    have hstep : ∀ σ, radSum (insert a S) σ ^ 2 =
        1 + radSign (σ a) * (2 * radSum S σ) + radSum S σ ^ 2 := by
      intro σ
      unfold radSum
      rw [Finset.sum_insert ha]
      have hs := radSign_sq (σ a)
      unfold radSum at *
      nlinarith
    rw [radExp_congr hstep, radExp_add, radExp_add, radExp_const, ih]
    rw [radExp_sign_mul_indep a (fun σ => 2 * radSum S σ)
      (fun σ => by rw [radSum_update_of_not_mem ha])]
    have hcard : (insert a S).card = S.card + 1 := by
      have hu : insert a S = S ∪ {a} := by ext x; simp [or_comm]
      have hd : Disjoint S {a} := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        rw [Finset.mem_singleton] at hx2; exact ha (hx2 ▸ hx1)
      rw [hu, Finset.card_union_of_disjoint hd, Finset.card_singleton]
    rw [hcard, Nat.cast_add, Nat.cast_one]
    ring

lemma radExp_fourth {n : ℕ} (S : Finset (Fin n)) :
    radExp n (fun σ => radSum S σ ^ 4) = 3 * (S.card : ℝ) ^ 2 - 2 * (S.card : ℝ) := by
  induction S using Finset.induction_on with
  | empty =>
    have h0 : ∀ σ, radSum (∅ : Finset (Fin n)) σ ^ 4 = 0 := by intro σ; simp [radSum]
    rw [radExp_congr h0, radExp_const, Finset.card_empty, Nat.cast_zero]
    ring
  | @insert a S ha ih =>
    have hstep : ∀ σ, radSum (insert a S) σ ^ 4 =
        1 + 6 * radSum S σ ^ 2 + radSum S σ ^ 4 +
          radSign (σ a) * (4 * radSum S σ + 4 * radSum S σ ^ 3) := by
      intro σ
      have hsum : radSum (insert a S) σ = radSign (σ a) + radSum S σ := by
        unfold radSum; exact Finset.sum_insert ha
      rw [hsum]
      have hs := radSign_sq (σ a)
      have hs3 : radSign (σ a) ^ 3 = radSign (σ a) := by
        calc radSign (σ a) ^ 3 = radSign (σ a) ^ 2 * radSign (σ a) := by ring
          _ = 1 * radSign (σ a) := by rw [hs]
          _ = radSign (σ a) := one_mul _
      have hs4 : radSign (σ a) ^ 4 = 1 := by
        calc radSign (σ a) ^ 4 = (radSign (σ a) ^ 2) ^ 2 := by ring
          _ = 1 ^ 2 := by rw [hs]
          _ = 1 := one_pow 2
      have hexp : (radSign (σ a) + radSum S σ) ^ 4 =
          radSign (σ a) ^ 4 + 4 * radSign (σ a) ^ 3 * radSum S σ +
            6 * radSign (σ a) ^ 2 * radSum S σ ^ 2 +
            4 * radSign (σ a) * radSum S σ ^ 3 + radSum S σ ^ 4 := by ring
      rw [hexp, hs, hs3, hs4]
      ring
    rw [radExp_congr hstep, radExp_add, radExp_add, radExp_add, radExp_const,
      radExp_const_mul, radExp_sq S, ih]
    rw [radExp_sign_mul_indep a (fun σ => 4 * radSum S σ + 4 * radSum S σ ^ 3)
      (fun σ => by rw [radSum_update_of_not_mem ha])]
    have hcard : (insert a S).card = S.card + 1 := by
      have hu : insert a S = S ∪ {a} := by ext x; simp [or_comm]
      have hd : Disjoint S {a} := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        rw [Finset.mem_singleton] at hx2; exact ha (hx2 ▸ hx1)
      rw [hu, Finset.card_union_of_disjoint hd, Finset.card_singleton]
    rw [hcard, Nat.cast_add, Nat.cast_one]
    ring

lemma radExp_sq_mul_sq_disjoint {n : ℕ} {S T : Finset (Fin n)} (hST : Disjoint S T) :
    radExp n (fun σ => radSum S σ ^ 2 * radSum T σ ^ 2) = (S.card : ℝ) * (T.card : ℝ) := by
  induction S using Finset.induction_on with
  | empty =>
    have h0 : ∀ σ, radSum (∅ : Finset (Fin n)) σ ^ 2 * radSum T σ ^ 2 = 0 := by
      intro σ; simp [radSum]
    rw [radExp_congr h0, radExp_const, Finset.card_empty, Nat.cast_zero, zero_mul]
  | @insert a S ha ih =>
    have haT : a ∉ T := Finset.disjoint_left.mp hST (Finset.mem_insert_self a S)
    have hST' : Disjoint S T := Finset.disjoint_of_subset_left (Finset.subset_insert a S) hST
    have hstep : ∀ σ, radSum (insert a S) σ ^ 2 * radSum T σ ^ 2 =
        radSum T σ ^ 2 + radSum S σ ^ 2 * radSum T σ ^ 2 +
          radSign (σ a) * (2 * radSum S σ * radSum T σ ^ 2) := by
      intro σ
      have hsum : radSum (insert a S) σ = radSign (σ a) + radSum S σ := by
        unfold radSum; exact Finset.sum_insert ha
      rw [hsum]
      have hs := radSign_sq (σ a)
      have hexp : (radSign (σ a) + radSum S σ) ^ 2 =
          radSign (σ a) ^ 2 + 2 * radSign (σ a) * radSum S σ + radSum S σ ^ 2 := by ring
      rw [hexp, hs]
      ring
    rw [radExp_congr hstep, radExp_add, radExp_add, radExp_sq T, ih hST']
    rw [radExp_sign_mul_indep a (fun σ => 2 * radSum S σ * radSum T σ ^ 2)
      (fun σ => by rw [radSum_update_of_not_mem ha, radSum_update_of_not_mem haT])]
    have hcard : (insert a S).card = S.card + 1 := by
      have hu : insert a S = S ∪ {a} := by ext x; simp [or_comm]
      have hd : Disjoint S {a} := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        rw [Finset.mem_singleton] at hx2; exact ha (hx2 ▸ hx1)
      rw [hu, Finset.card_union_of_disjoint hd, Finset.card_singleton]
    rw [hcard, Nat.cast_add, Nat.cast_one]
    ring

/-- Master centered-Rademacher product expectation given fixed flip indicators `b`. -/
lemma radExp_centered_mul {n : ℕ} (b : Fin n → Bool) (μ₁ qA₁ qD₁ μ₂ qA₂ qD₂ : ℝ) :
    radExp n (fun σ =>
      (μ₁ + qA₁ * (AVal (toConfig b σ) ^ 2 - ((n : ℝ) - (flipCount b : ℝ))) +
            qD₁ * (DVal (toConfig b σ) ^ 2 - (flipCount b : ℝ))) *
      (μ₂ + qA₂ * (AVal (toConfig b σ) ^ 2 - ((n : ℝ) - (flipCount b : ℝ))) +
            qD₂ * (DVal (toConfig b σ) ^ 2 - (flipCount b : ℝ)))) =
    μ₁ * μ₂ +
      2 * qA₁ * qA₂ * (((n : ℝ) - (flipCount b : ℝ)) * ((n : ℝ) - (flipCount b : ℝ) - 1)) +
      2 * qD₁ * qD₂ * ((flipCount b : ℝ) * ((flipCount b : ℝ) - 1)) := by
  let S0 := Finset.univ.filter fun k : Fin n => b k = false
  let S1 := Finset.univ.filter fun k : Fin n => b k = true
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]; intro k h0 h1
    simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
    rw [h0] at h1; simp at h1
  have hS1_card : (S1.card : ℝ) = (flipCount b : ℝ) := rfl
  have hS0_card : (S0.card : ℝ) = (n : ℝ) - (flipCount b : ℝ) := by
    have hcomp : S0 = S1ᶜ := by
      ext k; simp only [S0, S1, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
      cases b k <;> simp
    have hle : S1.card ≤ n := by
      calc S1.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
        _ = n := by simp
    rw [hcomp, Finset.card_compl, Fintype.card_fin, Nat.cast_sub hle, hS1_card]
  set m0 : ℝ := (n : ℝ) - (flipCount b : ℝ)
  set m1 : ℝ := (flipCount b : ℝ)
  have hexp : ∀ σ : Fin n → Bool,
      (μ₁ + qA₁ * (AVal (toConfig b σ) ^ 2 - m0) + qD₁ * (DVal (toConfig b σ) ^ 2 - m1)) *
      (μ₂ + qA₂ * (AVal (toConfig b σ) ^ 2 - m0) + qD₂ * (DVal (toConfig b σ) ^ 2 - m1)) =
      (μ₁ - qA₁ * m0 - qD₁ * m1) * (μ₂ - qA₂ * m0 - qD₂ * m1) +
      ((μ₁ - qA₁ * m0 - qD₁ * m1) * qA₂ + qA₁ * (μ₂ - qA₂ * m0 - qD₂ * m1)) * radSum S0 σ ^ 2 +
      ((μ₁ - qA₁ * m0 - qD₁ * m1) * qD₂ + qD₁ * (μ₂ - qA₂ * m0 - qD₂ * m1)) * radSum S1 σ ^ 2 +
      (qA₁ * qA₂) * radSum S0 σ ^ 4 +
      (qD₁ * qD₂) * radSum S1 σ ^ 4 +
      (qA₁ * qD₂ + qD₁ * qA₂) * (radSum S0 σ ^ 2 * radSum S1 σ ^ 2) := by
    intro σ
    rw [AVal_toConfig b σ, DVal_toConfig b σ]
    change (μ₁ + qA₁ * (radSum S0 σ ^ 2 - m0) + qD₁ * (radSum S1 σ ^ 2 - m1)) *
      (μ₂ + qA₂ * (radSum S0 σ ^ 2 - m0) + qD₂ * (radSum S1 σ ^ 2 - m1)) = _
    ring
  rw [radExp_congr hexp]
  simp only [radExp_add, radExp_const, radExp_const_mul,
    radExp_sq S0, radExp_sq S1, radExp_fourth S0, radExp_fourth S1,
    radExp_sq_mul_sq_disjoint hdisj, hS0_card, hS1_card]
  ring

/-! ### Central binomial moments `𝔼[X^0], …, 𝔼[X^8]` by induction on `n` -/

/-- Explicit bijection `Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool)` via `Fin.cons`. -/
def boolSuccEquiv (n : ℕ) : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, fun i => f i.succ)
  left_inv p := by rcases p with ⟨a, b⟩; rfl
  right_inv f := by
    ext k
    cases k using Fin.cases with
    | zero => rfl
    | succ i => rfl

lemma binExp_add (n : ℕ) (p : ℝ) (f g : (Fin n → Bool) → ℝ) :
    binExp n p (fun b => f b + g b) = binExp n p f + binExp n p g := by
  unfold binExp
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro b _; ring

lemma binExp_const_mul (n : ℕ) (p c : ℝ) (f : (Fin n → Bool) → ℝ) :
    binExp n p (fun b => c * f b) = c * binExp n p f := by
  unfold binExp
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro b _; ring

lemma binExp_congr {n : ℕ} {p : ℝ} {f g : (Fin n → Bool) → ℝ} (h : ∀ b, f b = g b) :
    binExp n p f = binExp n p g := by
  unfold binExp
  exact Finset.sum_congr rfl (fun b _ => by rw [h b])

lemma binExp_succ (n : ℕ) (p : ℝ) (F : (Fin (n + 1) → Bool) → ℝ) :
    binExp (n + 1) p F =
      (1 - p) * binExp n p (fun b => F (Fin.cons false b)) +
        p * binExp n p (fun b => F (Fin.cons true b)) := by
  unfold binExp
  rw [← Fintype.sum_equiv (boolSuccEquiv n)
    (fun q => binWeight (n + 1) p (Fin.cons q.1 q.2) * F (Fin.cons q.1 q.2))
    (fun f => binWeight (n + 1) p f * F f)
    (fun _ => rfl)]
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  have hwt : ∀ (c : Bool) (b : Fin n → Bool),
      binWeight (n + 1) p (Fin.cons c b) = (if c then p else 1 - p) * binWeight n p b := by
    intro c b
    unfold binWeight
    rw [Fin.prod_univ_succ]
    simp
  simp only [hwt, ↓reduceIte, Bool.false_eq_true]
  rw [Finset.mul_sum, Finset.mul_sum]
  have h1 : ∑ b : Fin n → Bool, p * binWeight n p b * F (Fin.cons true b) =
      ∑ b : Fin n → Bool, p * (binWeight n p b * F (Fin.cons true b)) :=
    Finset.sum_congr rfl (fun b _ => by ring)
  have h2 : ∑ b : Fin n → Bool, (1 - p) * binWeight n p b * F (Fin.cons false b) =
      ∑ b : Fin n → Bool, (1 - p) * (binWeight n p b * F (Fin.cons false b)) :=
    Finset.sum_congr rfl (fun b _ => by ring)
  rw [h1, h2, add_comm]

lemma binX_cons_false (n : ℕ) (p : ℝ) (b : Fin n → Bool) :
    binX (n + 1) p (Fin.cons false b) = binX n p b - p := by
  unfold binX flipCount
  have hcard : (Finset.univ.filter fun k : Fin (n + 1) =>
      (Fin.cons false b : Fin (n + 1) → Bool) k = true).card =
      (Finset.univ.filter fun k : Fin n => b k = true).card := by
    refine Finset.card_bij (fun k hk => k.pred (by
      intro hk0; subst hk0; have h := (Finset.mem_filter.mp hk).2; simp at h)) ?_ ?_ ?_
    · intro k hk
      have hk_true : (Fin.cons false b : Fin (n + 1) → Bool) k = true := (Finset.mem_filter.mp hk).2
      cases k using Fin.cases with
      | zero => simp at hk_true
      | succ i =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.pred_succ]
        simpa using hk_true
    · intro k1 hk1 k2 hk2 heq
      have h1 : k1 ≠ 0 := by intro h; subst h; have := (Finset.mem_filter.mp hk1).2; simp at this
      have h2 : k2 ≠ 0 := by intro h; subst h; have := (Finset.mem_filter.mp hk2).2; simp at this
      rw [← Fin.succ_pred k1 h1, ← Fin.succ_pred k2 h2, heq]
    · intro i hi
      refine ⟨i.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa using (Finset.mem_filter.mp hi).2⟩, Fin.pred_succ i⟩
  rw [hcard, Nat.cast_add, Nat.cast_one]
  ring

lemma binX_cons_true (n : ℕ) (p : ℝ) (b : Fin n → Bool) :
    binX (n + 1) p (Fin.cons true b) = binX n p b + (1 - p) := by
  unfold binX flipCount
  have hcard : (Finset.univ.filter fun k : Fin (n + 1) =>
      (Fin.cons true b : Fin (n + 1) → Bool) k = true).card =
      (Finset.univ.filter fun k : Fin n => b k = true).card + 1 := by
    let S := Finset.univ.filter fun k : Fin (n + 1) =>
      (Fin.cons true b : Fin (n + 1) → Bool) k = true
    have h0mem : (0 : Fin (n + 1)) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have herase : (S.erase 0).card = (Finset.univ.filter fun k : Fin n => b k = true).card := by
      refine Finset.card_bij (fun k hk => k.pred (Finset.mem_erase.mp hk).1) ?_ ?_ ?_
      · intro k hk
        have hne := (Finset.mem_erase.mp hk).1
        have hmem := (Finset.mem_filter.mp (Finset.mem_erase.mp hk).2).2
        cases k using Fin.cases with
        | zero => exact absurd rfl hne
        | succ i =>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.pred_succ]
          simpa using hmem
      · intro k1 hk1 k2 hk2 heq
        have h1 := (Finset.mem_erase.mp hk1).1
        have h2 := (Finset.mem_erase.mp hk2).1
        rw [← Fin.succ_pred k1 h1, ← Fin.succ_pred k2 h2, heq]
      · intro i hi
        refine ⟨i.succ, Finset.mem_erase.mpr ⟨Fin.succ_ne_zero i,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa using (Finset.mem_filter.mp hi).2⟩⟩, Fin.pred_succ i⟩
    have hadd := Finset.card_erase_add_one h0mem
    exact hadd.symm.trans (congrArg (· + 1) herase)
  rw [hcard, Nat.cast_add, Nat.cast_add, Nat.cast_one]
  ring

lemma binX_zero (p : ℝ) (b : Fin 0 → Bool) : binX 0 p b = 0 := by
  unfold binX flipCount
  simp

lemma binExp_const (n : ℕ) (p c : ℝ) : binExp n p (fun _ => c) = c := by
  induction n with
  | zero =>
    unfold binExp binWeight
    simp
  | succ n ih =>
    rw [binExp_succ, ih]
    ring

/-- Explicit central binomial moments `𝔼[X^2]` through `𝔼[X^8]` in `(n, w, r)`. -/
def momX2 (n : ℕ) (p : ℝ) : ℝ := (n : ℝ) * wOfP p
def momX3 (n : ℕ) (p : ℝ) : ℝ := (n : ℝ) * wOfP p * rOfP p
def momX4 (n : ℕ) (p : ℝ) : ℝ :=
  3 * (n : ℝ) ^ 2 * wOfP p ^ 2 + (n : ℝ) * (wOfP p - 6 * wOfP p ^ 2)
def momX5 (n : ℕ) (p : ℝ) : ℝ :=
  10 * (n : ℝ) ^ 2 * wOfP p ^ 2 * rOfP p + (n : ℝ) * rOfP p * (wOfP p - 12 * wOfP p ^ 2)
def momX6 (n : ℕ) (p : ℝ) : ℝ :=
  15 * (n : ℝ) ^ 3 * wOfP p ^ 3 +
    (n : ℝ) ^ 2 * (25 * wOfP p ^ 2 - 130 * wOfP p ^ 3) +
    (n : ℝ) * (wOfP p - 30 * wOfP p ^ 2 + 120 * wOfP p ^ 3)
def momX7 (n : ℕ) (p : ℝ) : ℝ :=
  105 * (n : ℝ) ^ 3 * wOfP p ^ 3 * rOfP p +
    (n : ℝ) ^ 2 * rOfP p * (56 * wOfP p ^ 2 - 462 * wOfP p ^ 3) +
    (n : ℝ) * rOfP p * (wOfP p - 60 * wOfP p ^ 2 + 360 * wOfP p ^ 3)
def momX8 (n : ℕ) (p : ℝ) : ℝ :=
  105 * (n : ℝ) ^ 4 * wOfP p ^ 4 +
    (n : ℝ) ^ 3 * (490 * wOfP p ^ 3 - 2380 * wOfP p ^ 4) +
    (n : ℝ) ^ 2 * (119 * wOfP p ^ 2 - 2156 * wOfP p ^ 3 + 7308 * wOfP p ^ 4) +
    (n : ℝ) * (wOfP p - 126 * wOfP p ^ 2 + 1680 * wOfP p ^ 3 - 5040 * wOfP p ^ 4)

lemma binExp_X1 (n : ℕ) (p : ℝ) : binExp n p (fun b => binX n p b) = 0 := by
  induction n with
  | zero => rw [binExp_congr (fun b => binX_zero p b), binExp_const]
  | succ n ih =>
    rw [binExp_succ]
    have hF : ∀ b, binX (n + 1) p (Fin.cons false b) = binX n p b + (-p) := fun b => by
      rw [binX_cons_false]; ring
    have hT : ∀ b, binX (n + 1) p (Fin.cons true b) = binX n p b + (1 - p) := fun b => by
      rw [binX_cons_true]
    rw [binExp_congr hF, binExp_congr hT, binExp_add, binExp_add, ih, binExp_const, binExp_const]
    ring

lemma binExp_X2 (n : ℕ) (p : ℝ) : binExp n p (fun b => binX n p b ^ 2) = momX2 n p := by
  induction n with
  | zero =>
    rw [binExp_congr (fun b => by rw [binX_zero]), binExp_const]
    simp [momX2]
  | succ n ih =>
    rw [binExp_succ]
    have hF : ∀ b, binX (n + 1) p (Fin.cons false b) ^ 2 =
        binX n p b ^ 2 + (-2 * p) * binX n p b + p ^ 2 := fun b => by
      rw [binX_cons_false]; ring
    have hT : ∀ b, binX (n + 1) p (Fin.cons true b) ^ 2 =
        binX n p b ^ 2 + (2 * (1 - p)) * binX n p b + (1 - p) ^ 2 := fun b => by
      rw [binX_cons_true]; ring
    rw [binExp_congr hF, binExp_congr hT]
    simp only [binExp_add, binExp_const_mul, binExp_const, binExp_X1, ih]
    unfold momX2 wOfP; push_cast; ring

lemma binExp_X3 (n : ℕ) (p : ℝ) : binExp n p (fun b => binX n p b ^ 3) = momX3 n p := by
  induction n with
  | zero =>
    rw [binExp_congr (fun b => by rw [binX_zero]), binExp_const]
    simp [momX3]
  | succ n ih =>
    rw [binExp_succ]
    have hF : ∀ b, binX (n + 1) p (Fin.cons false b) ^ 3 =
        binX n p b ^ 3 + (-3 * p) * binX n p b ^ 2 + (3 * p ^ 2) * binX n p b + (-p ^ 3) := fun b => by
      rw [binX_cons_false]; ring
    have hT : ∀ b, binX (n + 1) p (Fin.cons true b) ^ 3 =
        binX n p b ^ 3 + (3 * (1 - p)) * binX n p b ^ 2 + (3 * (1 - p) ^ 2) * binX n p b +
          (1 - p) ^ 3 := fun b => by
      rw [binX_cons_true]; ring
    rw [binExp_congr hF, binExp_congr hT]
    simp only [binExp_add, binExp_const_mul, binExp_const, binExp_X1, binExp_X2, ih]
    unfold momX3 momX2 wOfP rOfP; push_cast; ring

lemma binExp_X4 (n : ℕ) (p : ℝ) : binExp n p (fun b => binX n p b ^ 4) = momX4 n p := by
  induction n with
  | zero =>
    rw [binExp_congr (fun b => by rw [binX_zero]), binExp_const]
    simp [momX4]
  | succ n ih =>
    rw [binExp_succ]
    have hF : ∀ b, binX (n + 1) p (Fin.cons false b) ^ 4 =
        binX n p b ^ 4 + (-4 * p) * binX n p b ^ 3 + (6 * p ^ 2) * binX n p b ^ 2 +
          (-4 * p ^ 3) * binX n p b + p ^ 4 := fun b => by
      rw [binX_cons_false]; ring
    have hT : ∀ b, binX (n + 1) p (Fin.cons true b) ^ 4 =
        binX n p b ^ 4 + (4 * (1 - p)) * binX n p b ^ 3 + (6 * (1 - p) ^ 2) * binX n p b ^ 2 +
          (4 * (1 - p) ^ 3) * binX n p b + (1 - p) ^ 4 := fun b => by
      rw [binX_cons_true]; ring
    rw [binExp_congr hF, binExp_congr hT]
    simp only [binExp_add, binExp_const_mul, binExp_const, binExp_X1, binExp_X2, binExp_X3, ih]
    unfold momX4 momX3 momX2 wOfP rOfP; push_cast; ring

lemma binExp_X5 (n : ℕ) (p : ℝ) : binExp n p (fun b => binX n p b ^ 5) = momX5 n p := by
  induction n with
  | zero =>
    rw [binExp_congr (fun b => by rw [binX_zero]), binExp_const]
    simp [momX5]
  | succ n ih =>
    rw [binExp_succ]
    have hF : ∀ b, binX (n + 1) p (Fin.cons false b) ^ 5 =
        binX n p b ^ 5 + (-5 * p) * binX n p b ^ 4 + (10 * p ^ 2) * binX n p b ^ 3 +
          (-10 * p ^ 3) * binX n p b ^ 2 + (5 * p ^ 4) * binX n p b + (-p ^ 5) := fun b => by
      rw [binX_cons_false]; ring
    have hT : ∀ b, binX (n + 1) p (Fin.cons true b) ^ 5 =
        binX n p b ^ 5 + (5 * (1 - p)) * binX n p b ^ 4 + (10 * (1 - p) ^ 2) * binX n p b ^ 3 +
          (10 * (1 - p) ^ 3) * binX n p b ^ 2 + (5 * (1 - p) ^ 4) * binX n p b +
          (1 - p) ^ 5 := fun b => by
      rw [binX_cons_true]; ring
    rw [binExp_congr hF, binExp_congr hT]
    simp only [binExp_add, binExp_const_mul, binExp_const, binExp_X1, binExp_X2, binExp_X3,
      binExp_X4, ih]
    unfold momX5 momX4 momX3 momX2 wOfP rOfP; push_cast; ring

lemma binExp_X6 (n : ℕ) (p : ℝ) : binExp n p (fun b => binX n p b ^ 6) = momX6 n p := by
  induction n with
  | zero =>
    rw [binExp_congr (fun b => by rw [binX_zero]), binExp_const]
    simp [momX6]
  | succ n ih =>
    rw [binExp_succ]
    have hF : ∀ b, binX (n + 1) p (Fin.cons false b) ^ 6 =
        binX n p b ^ 6 + (-6 * p) * binX n p b ^ 5 + (15 * p ^ 2) * binX n p b ^ 4 +
          (-20 * p ^ 3) * binX n p b ^ 3 + (15 * p ^ 4) * binX n p b ^ 2 +
          (-6 * p ^ 5) * binX n p b + p ^ 6 := fun b => by
      rw [binX_cons_false]; ring
    have hT : ∀ b, binX (n + 1) p (Fin.cons true b) ^ 6 =
        binX n p b ^ 6 + (6 * (1 - p)) * binX n p b ^ 5 + (15 * (1 - p) ^ 2) * binX n p b ^ 4 +
          (20 * (1 - p) ^ 3) * binX n p b ^ 3 + (15 * (1 - p) ^ 4) * binX n p b ^ 2 +
          (6 * (1 - p) ^ 5) * binX n p b + (1 - p) ^ 6 := fun b => by
      rw [binX_cons_true]; ring
    rw [binExp_congr hF, binExp_congr hT]
    simp only [binExp_add, binExp_const_mul, binExp_const, binExp_X1, binExp_X2, binExp_X3,
      binExp_X4, binExp_X5, ih]
    unfold momX6 momX5 momX4 momX3 momX2 wOfP rOfP; push_cast; ring

lemma binExp_X7 (n : ℕ) (p : ℝ) : binExp n p (fun b => binX n p b ^ 7) = momX7 n p := by
  induction n with
  | zero =>
    rw [binExp_congr (fun b => by rw [binX_zero]), binExp_const]
    simp [momX7]
  | succ n ih =>
    rw [binExp_succ]
    have hF : ∀ b, binX (n + 1) p (Fin.cons false b) ^ 7 =
        binX n p b ^ 7 + (-7 * p) * binX n p b ^ 6 + (21 * p ^ 2) * binX n p b ^ 5 +
          (-35 * p ^ 3) * binX n p b ^ 4 + (35 * p ^ 4) * binX n p b ^ 3 +
          (-21 * p ^ 5) * binX n p b ^ 2 + (7 * p ^ 6) * binX n p b + (-p ^ 7) := fun b => by
      rw [binX_cons_false]; ring
    have hT : ∀ b, binX (n + 1) p (Fin.cons true b) ^ 7 =
        binX n p b ^ 7 + (7 * (1 - p)) * binX n p b ^ 6 + (21 * (1 - p) ^ 2) * binX n p b ^ 5 +
          (35 * (1 - p) ^ 3) * binX n p b ^ 4 + (35 * (1 - p) ^ 4) * binX n p b ^ 3 +
          (21 * (1 - p) ^ 5) * binX n p b ^ 2 + (7 * (1 - p) ^ 6) * binX n p b +
          (1 - p) ^ 7 := fun b => by
      rw [binX_cons_true]; ring
    rw [binExp_congr hF, binExp_congr hT]
    simp only [binExp_add, binExp_const_mul, binExp_const, binExp_X1, binExp_X2, binExp_X3,
      binExp_X4, binExp_X5, binExp_X6, ih]
    unfold momX7 momX6 momX5 momX4 momX3 momX2 wOfP rOfP; push_cast; ring

lemma binExp_X8 (n : ℕ) (p : ℝ) : binExp n p (fun b => binX n p b ^ 8) = momX8 n p := by
  induction n with
  | zero =>
    rw [binExp_congr (fun b => by rw [binX_zero]), binExp_const]
    simp [momX8]
  | succ n ih =>
    rw [binExp_succ]
    have hF : ∀ b, binX (n + 1) p (Fin.cons false b) ^ 8 =
        binX n p b ^ 8 + (-8 * p) * binX n p b ^ 7 + (28 * p ^ 2) * binX n p b ^ 6 +
          (-56 * p ^ 3) * binX n p b ^ 5 + (70 * p ^ 4) * binX n p b ^ 4 +
          (-56 * p ^ 5) * binX n p b ^ 3 + (28 * p ^ 6) * binX n p b ^ 2 +
          (-8 * p ^ 7) * binX n p b + p ^ 8 := fun b => by
      rw [binX_cons_false]; ring
    have hT : ∀ b, binX (n + 1) p (Fin.cons true b) ^ 8 =
        binX n p b ^ 8 + (8 * (1 - p)) * binX n p b ^ 7 + (28 * (1 - p) ^ 2) * binX n p b ^ 6 +
          (56 * (1 - p) ^ 3) * binX n p b ^ 5 + (70 * (1 - p) ^ 4) * binX n p b ^ 4 +
          (56 * (1 - p) ^ 5) * binX n p b ^ 3 + (28 * (1 - p) ^ 6) * binX n p b ^ 2 +
          (8 * (1 - p) ^ 7) * binX n p b + (1 - p) ^ 8 := fun b => by
      rw [binX_cons_true]; ring
    rw [binExp_congr hF, binExp_congr hT]
    simp only [binExp_add, binExp_const_mul, binExp_const, binExp_X1, binExp_X2, binExp_X3,
      binExp_X4, binExp_X5, binExp_X6, binExp_X7, ih]
    unfold momX8 momX7 momX6 momX5 momX4 momX3 momX2 wOfP rOfP; push_cast; ring

/-! ### Master polynomial-product evaluator for `configExp` -/

/-- Degree-≤4 polynomial in `X`. -/
structure Poly4 where
  c0 : ℝ
  c1 : ℝ
  c2 : ℝ
  c3 : ℝ
  c4 : ℝ

def Poly4.eval (P : Poly4) (x : ℝ) : ℝ :=
  P.c0 + P.c1 * x + P.c2 * x ^ 2 + P.c3 * x ^ 3 + P.c4 * x ^ 4

/-- Degree-≤2 polynomial in `X`. -/
structure Poly2 where
  c0 : ℝ
  c1 : ℝ
  c2 : ℝ

def Poly2.eval (P : Poly2) (x : ℝ) : ℝ :=
  P.c0 + P.c1 * x + P.c2 * x ^ 2

def Poly2.mulLin (P : Poly2) (a b : ℝ) : Poly4 where
  c0 := P.c0 * a
  c1 := P.c0 * b + P.c1 * a
  c2 := P.c1 * b + P.c2 * a
  c3 := P.c2 * b
  c4 := 0

lemma Poly2.mulLin_eval (P : Poly2) (a b x : ℝ) :
    (P.mulLin a b).eval x = P.eval x * (a + b * x) := by
  unfold Poly4.eval Poly2.mulLin Poly2.eval; ring

/-- Exact binomial expectation `𝔼[P(X) Q(X)]` for two degree-≤4 polynomials in `X`. -/
def evalProd4 (n : ℕ) (p : ℝ) (P Q : Poly4) : ℝ :=
  (P.c0 * Q.c0) +
  (P.c0 * Q.c2 + P.c1 * Q.c1 + P.c2 * Q.c0) * momX2 n p +
  (P.c0 * Q.c3 + P.c1 * Q.c2 + P.c2 * Q.c1 + P.c3 * Q.c0) * momX3 n p +
  (P.c0 * Q.c4 + P.c1 * Q.c3 + P.c2 * Q.c2 + P.c3 * Q.c1 + P.c4 * Q.c0) * momX4 n p +
  (P.c1 * Q.c4 + P.c2 * Q.c3 + P.c3 * Q.c2 + P.c4 * Q.c1) * momX5 n p +
  (P.c2 * Q.c4 + P.c3 * Q.c3 + P.c4 * Q.c2) * momX6 n p +
  (P.c3 * Q.c4 + P.c4 * Q.c3) * momX7 n p +
  (P.c4 * Q.c4) * momX8 n p

lemma binExp_poly4_mul (n : ℕ) (p : ℝ) (P Q : Poly4) :
    binExp n p (fun b => P.eval (binX n p b) * Q.eval (binX n p b)) = evalProd4 n p P Q := by
  have hexp : ∀ b, P.eval (binX n p b) * Q.eval (binX n p b) =
      (P.c0 * Q.c0) +
      (P.c0 * Q.c1 + P.c1 * Q.c0) * binX n p b +
      (P.c0 * Q.c2 + P.c1 * Q.c1 + P.c2 * Q.c0) * binX n p b ^ 2 +
      (P.c0 * Q.c3 + P.c1 * Q.c2 + P.c2 * Q.c1 + P.c3 * Q.c0) * binX n p b ^ 3 +
      (P.c0 * Q.c4 + P.c1 * Q.c3 + P.c2 * Q.c2 + P.c3 * Q.c1 + P.c4 * Q.c0) * binX n p b ^ 4 +
      (P.c1 * Q.c4 + P.c2 * Q.c3 + P.c3 * Q.c2 + P.c4 * Q.c1) * binX n p b ^ 5 +
      (P.c2 * Q.c4 + P.c3 * Q.c3 + P.c4 * Q.c2) * binX n p b ^ 6 +
      (P.c3 * Q.c4 + P.c4 * Q.c3) * binX n p b ^ 7 +
      (P.c4 * Q.c4) * binX n p b ^ 8 := by
    intro b; unfold Poly4.eval; ring
  rw [binExp_congr hexp]
  simp only [binExp_add, binExp_const, binExp_const_mul, binExp_X1, binExp_X2, binExp_X3,
    binExp_X4, binExp_X5, binExp_X6, binExp_X7, binExp_X8]
  unfold evalProd4
  ring

/-- Master expectation formula for products of observables affine in `(A^2, D^2)`. -/
lemma configExp_centered_mul (n : ℕ) (p : ℝ)
    (F₁ F₂ : Config n → ℝ)
    (μ₁ μ₂ : Poly4) (qA₁ qD₁ qA₂ qD₂ : Poly2)
    (h1 : ∀ b σ, F₁ (toConfig b σ) =
      μ₁.eval (binX n p b) +
      qA₁.eval (binX n p b) * (AVal (toConfig b σ) ^ 2 - ((n : ℝ) - (flipCount b : ℝ))) +
      qD₁.eval (binX n p b) * (DVal (toConfig b σ) ^ 2 - (flipCount b : ℝ)))
    (h2 : ∀ b σ, F₂ (toConfig b σ) =
      μ₂.eval (binX n p b) +
      qA₂.eval (binX n p b) * (AVal (toConfig b σ) ^ 2 - ((n : ℝ) - (flipCount b : ℝ))) +
      qD₂.eval (binX n p b) * (DVal (toConfig b σ) ^ 2 - (flipCount b : ℝ))) :
    configExp n p (fun ω => F₁ ω * F₂ ω) =
      evalProd4 n p μ₁ μ₂ +
      2 * evalProd4 n p (qA₁.mulLin ((n : ℝ) * (1 - p)) (-1))
                        (qA₂.mulLin ((n : ℝ) * (1 - p) - 1) (-1)) +
      2 * evalProd4 n p (qD₁.mulLin ((n : ℝ) * p) 1)
                        (qD₂.mulLin ((n : ℝ) * p - 1) 1) := by
  rw [configExp_eq_binExp_radExp]
  have hinner : ∀ b : Fin n → Bool,
      radExp n (fun σ => F₁ (toConfig b σ) * F₂ (toConfig b σ)) =
        μ₁.eval (binX n p b) * μ₂.eval (binX n p b) +
        2 * ((qA₁.mulLin ((n : ℝ) * (1 - p)) (-1)).eval (binX n p b) *
             (qA₂.mulLin ((n : ℝ) * (1 - p) - 1) (-1)).eval (binX n p b)) +
        2 * ((qD₁.mulLin ((n : ℝ) * p) 1).eval (binX n p b) *
             (qD₂.mulLin ((n : ℝ) * p - 1) 1).eval (binX n p b)) := by
    intro b
    rw [radExp_congr (fun σ => by rw [h1 b σ, h2 b σ])]
    rw [radExp_centered_mul b]
    rw [Poly2.mulLin_eval, Poly2.mulLin_eval, Poly2.mulLin_eval, Poly2.mulLin_eval]
    unfold binX
    ring
  rw [binExp_congr hinner, binExp_add, binExp_add, binExp_const_mul, binExp_const_mul,
    binExp_poly4_mul, binExp_poly4_mul, binExp_poly4_mul]

/-! ### Exact representations of `X, H_2, W_1, W_2, L, T_0, T_1, T_2, Z` -/

private def muH2 (n : ℕ) (p : ℝ) : Poly4 := ⟨-(n : ℝ) * p * (1 - p), -(1 - 2 * p), 1, 0, 0⟩
private def zeroP2 : Poly2 := ⟨0, 0, 0⟩

private def muL (p : ℝ) : Poly4 := ⟨0, 1 - 2 * p * (1 - p), 0, 0, 0⟩
private def qAL (p : ℝ) : Poly2 := ⟨-p ^ 2, 0, 0⟩
private def qDL (p : ℝ) : Poly2 := ⟨(1 - p) ^ 2, 0, 0⟩

private def muT0 (n : ℕ) (p : ℝ) : Poly4 :=
  ⟨2 * (n : ℝ) * p ^ 3 - 3 * (n : ℝ) * p ^ 2 + (n : ℝ) * p,
   2 * (n : ℝ) * p ^ 2 - 2 * (n : ℝ) * p + 2 * p ^ 2 - 2 * p + 1,
   2 * p - 1, 0, 0⟩

private def muT1 (n : ℕ) (p : ℝ) : Poly4 :=
  ⟨2 * (n : ℝ) ^ 2 * p ^ 4 - 4 * (n : ℝ) ^ 2 * p ^ 3 + 2 * (n : ℝ) ^ 2 * p ^ 2 +
     (n : ℝ) * p ^ 2 - (n : ℝ) * p,
   6 * (n : ℝ) * p ^ 3 - 9 * (n : ℝ) * p ^ 2 + 3 * (n : ℝ) * p + 2 * p - 1,
   2 * (n : ℝ) * p ^ 2 - 2 * (n : ℝ) * p + 4 * p ^ 2 - 4 * p + 2,
   2 * p - 1, 0⟩
private def qAT1 (p : ℝ) : Poly2 := ⟨-p ^ 2, -p ^ 2, 0⟩
private def qDT1 (p : ℝ) : Poly2 := ⟨-(1 - p) ^ 2, (1 - p) ^ 2, 0⟩

private def muT2 (n : ℕ) (p : ℝ) : Poly4 :=
  ⟨6 * (n : ℝ) ^ 2 * p ^ 5 - 15 * (n : ℝ) ^ 2 * p ^ 4 + 12 * (n : ℝ) ^ 2 * p ^ 3 -
     3 * (n : ℝ) ^ 2 * p ^ 2 + 6 * (n : ℝ) * p ^ 3 - 9 * (n : ℝ) * p ^ 2 + 3 * (n : ℝ) * p,
   6 * (n : ℝ) ^ 2 * p ^ 4 - 12 * (n : ℝ) ^ 2 * p ^ 3 + 6 * (n : ℝ) ^ 2 * p ^ 2 +
     14 * (n : ℝ) * p ^ 4 - 28 * (n : ℝ) * p ^ 3 + 24 * (n : ℝ) * p ^ 2 - 10 * (n : ℝ) * p +
     8 * p ^ 2 - 8 * p + 3,
   16 * (n : ℝ) * p ^ 3 - 24 * (n : ℝ) * p ^ 2 + 8 * (n : ℝ) * p +
     8 * p ^ 3 - 12 * p ^ 2 + 16 * p - 6,
   2 * (n : ℝ) * p ^ 2 - 2 * (n : ℝ) * p + 10 * p ^ 2 - 10 * p + 4,
   2 * p - 1⟩
private def qAT2 (n : ℕ) (p : ℝ) : Poly2 :=
  ⟨-(n : ℝ) * p ^ 4 + (n : ℝ) * p ^ 3 - 2 * p ^ 3 - p ^ 2, -2 * p ^ 3 - p ^ 2, -p ^ 2⟩
private def qDT2 (n : ℕ) (p : ℝ) : Poly2 :=
  ⟨(n : ℝ) * p ^ 4 - 3 * (n : ℝ) * p ^ 3 + 3 * (n : ℝ) * p ^ 2 - (n : ℝ) * p -
     2 * p ^ 3 + 7 * p ^ 2 - 8 * p + 3,
   2 * p ^ 3 - 7 * p ^ 2 + 8 * p - 3,
   (1 - p) ^ 2⟩

private def muZ (n : ℕ) (p : ℝ) : Poly4 :=
  ⟨10 * (n : ℝ) * p ^ 4 - 20 * (n : ℝ) * p ^ 3 + 13 * (n : ℝ) * p ^ 2 - 3 * (n : ℝ) * p,
   -2 * (n : ℝ) * p ^ 3 + 3 * (n : ℝ) * p ^ 2 - (n : ℝ) * p +
     24 * p ^ 3 - 36 * p ^ 2 + 18 * p - 3,
   14 * p ^ 2 - 14 * p + 4,
   2 * p - 1, 0⟩
private def qAZ (p : ℝ) : Poly2 := ⟨2 * p ^ 3 - 2 * p ^ 2, -p ^ 2, 0⟩
private def qDZ (p : ℝ) : Poly2 := ⟨-2 * p ^ 3 + 4 * p ^ 2 - 2 * p, (1 - p) ^ 2, 0⟩

private lemma repr_H2 (n : ℕ) (p : ℝ) (b σ : Fin n → Bool) :
    H2Val p (toConfig b σ) =
      (muH2 n p).eval (binX n p b) +
      zeroP2.eval (binX n p b) * (AVal (toConfig b σ) ^ 2 - ((n : ℝ) - (flipCount b : ℝ))) +
      zeroP2.eval (binX n p b) * (DVal (toConfig b σ) ^ 2 - (flipCount b : ℝ)) := by
  unfold H2Val muH2 zeroP2 Poly4.eval Poly2.eval nuOfNP rOfP wOfP
  rw [XVal_toConfig]
  ring

private lemma repr_L (n : ℕ) (p : ℝ) (b σ : Fin n → Bool) :
    LVal p (toConfig b σ) =
      (muL p).eval (binX n p b) +
      (qAL p).eval (binX n p b) * (AVal (toConfig b σ) ^ 2 - ((n : ℝ) - (flipCount b : ℝ))) +
      (qDL p).eval (binX n p b) * (DVal (toConfig b σ) ^ 2 - (flipCount b : ℝ)) := by
  unfold LVal W1Val W2Val muL qAL qDL Poly4.eval Poly2.eval sOfP binX
  ring

private lemma repr_T0 (n : ℕ) (p : ℝ) (b σ : Fin n → Bool) :
    T0Val p (toConfig b σ) =
      (muT0 n p).eval (binX n p b) +
      (qAL p).eval (binX n p b) * (AVal (toConfig b σ) ^ 2 - ((n : ℝ) - (flipCount b : ℝ))) +
      (qDL p).eval (binX n p b) * (DVal (toConfig b σ) ^ 2 - (flipCount b : ℝ)) := by
  unfold T0Val TfVal alphaVal betaVal muT0 qAL qDL Poly4.eval Poly2.eval sOfP binX
  rw [MCount_toConfig]
  ring

private lemma repr_T1 (n : ℕ) (p : ℝ) (b σ : Fin n → Bool) :
    T1Val p (toConfig b σ) =
      (muT1 n p).eval (binX n p b) +
      (qAT1 p).eval (binX n p b) * (AVal (toConfig b σ) ^ 2 - ((n : ℝ) - (flipCount b : ℝ))) +
      (qDT1 p).eval (binX n p b) * (DVal (toConfig b σ) ^ 2 - (flipCount b : ℝ)) := by
  unfold T1Val TfVal alphaVal betaVal muT1 qAT1 qDT1 Poly4.eval Poly2.eval sOfP binX
  rw [MCount_toConfig]
  ring

private lemma repr_T2 (n : ℕ) (p : ℝ) (b σ : Fin n → Bool) :
    T2Val p (toConfig b σ) =
      (muT2 n p).eval (binX n p b) +
      (qAT2 n p).eval (binX n p b) * (AVal (toConfig b σ) ^ 2 - ((n : ℝ) - (flipCount b : ℝ))) +
      (qDT2 n p).eval (binX n p b) * (DVal (toConfig b σ) ^ 2 - (flipCount b : ℝ)) := by
  unfold T2Val TfVal alphaVal betaVal muT2 qAT2 qDT2 Poly4.eval Poly2.eval nuOfNP rOfP sOfP wOfP binX
  rw [MCount_toConfig]
  ring

private lemma repr_Z (n : ℕ) (p : ℝ) (b σ : Fin n → Bool) :
    ZVal p (toConfig b σ) =
      (muZ n p).eval (binX n p b) +
      (qAZ p).eval (binX n p b) * (AVal (toConfig b σ) ^ 2 - ((n : ℝ) - (flipCount b : ℝ))) +
      (qDZ p).eval (binX n p b) * (DVal (toConfig b σ) ^ 2 - (flipCount b : ℝ)) := by
  unfold ZVal LVal LPrimeVal W1Val W2Val H3Val betaDW muZ qAZ qDZ Poly4.eval Poly2.eval
    nuOfNP rOfP sOfP wOfP
  rw [XVal_toConfig]
  unfold binX
  ring

/-! ### Exact quadratic-projection moments and orthogonal decomposition -/

lemma exp_X_sq (n : ℕ) (p : ℝ) :
    configExp n p (fun ω => XVal p ω ^ 2) = nuOfNP n p := by
  rw [configExp_eq_binExp_radExp]
  have h1 : ∀ b, radExp n (fun σ => XVal p (toConfig b σ) ^ 2) = binX n p b ^ 2 := fun b => by
    rw [radExp_congr (fun σ => by rw [XVal_toConfig]), radExp_const]
  rw [binExp_congr h1, binExp_X2]
  rfl

/-- Exact second and fourth moments of `A` and `D` (Appendix D, `finite_certificate_proofs.tex`). -/
theorem exp_A_D_moments (n : ℕ) (p : ℝ) :
    let u := (n : ℝ) * (1 - p)
    let q := (n : ℝ) * p
    configExp n p (fun ω => AVal ω ^ 2) = u ∧
    configExp n p (fun ω => DVal ω ^ 2) = q ∧
    configExp n p (fun ω => AVal ω ^ 4) = 3 * u ^ 2 + u * (-2 + 3 * p) ∧
    configExp n p (fun ω => DVal ω ^ 4) = 3 * q ^ 2 + q * (1 - 3 * p) ∧
    configExp n p (fun ω => AVal ω ^ 2 * DVal ω ^ 2) = (n : ℝ) * ((n : ℝ) - 1) * wOfP p := by
  intro u q
  have h1 : ∀ b σ, (1 : ℝ) =
      (⟨1, 0, 0, 0, 0⟩ : Poly4).eval (binX n p b) +
      zeroP2.eval (binX n p b) * (AVal (toConfig b σ) ^ 2 - ((n : ℝ) - (flipCount b : ℝ))) +
      zeroP2.eval (binX n p b) * (DVal (toConfig b σ) ^ 2 - (flipCount b : ℝ)) := by
    intro b σ; unfold Poly4.eval Poly2.eval zeroP2; ring
  have hA2_repr : ∀ b σ, AVal (toConfig b σ) ^ 2 =
      (⟨u, -1, 0, 0, 0⟩ : Poly4).eval (binX n p b) +
      (⟨1, 0, 0⟩ : Poly2).eval (binX n p b) * (AVal (toConfig b σ) ^ 2 - ((n : ℝ) - (flipCount b : ℝ))) +
      zeroP2.eval (binX n p b) * (DVal (toConfig b σ) ^ 2 - (flipCount b : ℝ)) := by
    intro b σ; unfold Poly4.eval Poly2.eval zeroP2 binX u; ring
  have hD2_repr : ∀ b σ, DVal (toConfig b σ) ^ 2 =
      (⟨q, 1, 0, 0, 0⟩ : Poly4).eval (binX n p b) +
      zeroP2.eval (binX n p b) * (AVal (toConfig b σ) ^ 2 - ((n : ℝ) - (flipCount b : ℝ))) +
      (⟨1, 0, 0⟩ : Poly2).eval (binX n p b) * (DVal (toConfig b σ) ^ 2 - (flipCount b : ℝ)) := by
    intro b σ; unfold Poly4.eval Poly2.eval zeroP2 binX q; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := configExp_centered_mul n p (fun ω => AVal ω ^ 2) (fun _ => 1)
      ⟨u, -1, 0, 0, 0⟩ ⟨1, 0, 0, 0, 0⟩ ⟨1, 0, 0⟩ zeroP2 zeroP2 zeroP2 hA2_repr h1
    simpa [evalProd4, Poly2.mulLin, zeroP2, momX2, momX3, momX4, momX5, momX6, momX7, momX8] using this
  · have := configExp_centered_mul n p (fun ω => DVal ω ^ 2) (fun _ => 1)
      ⟨q, 1, 0, 0, 0⟩ ⟨1, 0, 0, 0, 0⟩ zeroP2 ⟨1, 0, 0⟩ zeroP2 zeroP2 hD2_repr h1
    simpa [evalProd4, Poly2.mulLin, zeroP2, momX2, momX3, momX4, momX5, momX6, momX7, momX8] using this
  · have h4 := configExp_centered_mul n p (fun ω => AVal ω ^ 2) (fun ω => AVal ω ^ 2)
      ⟨u, -1, 0, 0, 0⟩ ⟨u, -1, 0, 0, 0⟩ ⟨1, 0, 0⟩ zeroP2 ⟨1, 0, 0⟩ zeroP2 hA2_repr hA2_repr
    have hpow : (fun ω : Config n => AVal ω ^ 4) = fun ω => AVal ω ^ 2 * AVal ω ^ 2 := by
      ext ω; ring
    rw [hpow, h4]
    dsimp [evalProd4, Poly2.mulLin, zeroP2, momX2, momX3, momX4, momX5, momX6, momX7, momX8, wOfP, rOfP, u]
    ring
  · have h4 := configExp_centered_mul n p (fun ω => DVal ω ^ 2) (fun ω => DVal ω ^ 2)
      ⟨q, 1, 0, 0, 0⟩ ⟨q, 1, 0, 0, 0⟩ zeroP2 ⟨1, 0, 0⟩ zeroP2 ⟨1, 0, 0⟩ hD2_repr hD2_repr
    have hpow : (fun ω : Config n => DVal ω ^ 4) = fun ω => DVal ω ^ 2 * DVal ω ^ 2 := by
      ext ω; ring
    rw [hpow, h4]
    dsimp [evalProd4, Poly2.mulLin, zeroP2, momX2, momX3, momX4, momX5, momX6, momX7, momX8, wOfP, rOfP, q]
    ring
  · have hAD := configExp_centered_mul n p (fun ω => AVal ω ^ 2) (fun ω => DVal ω ^ 2)
      ⟨u, -1, 0, 0, 0⟩ ⟨q, 1, 0, 0, 0⟩ ⟨1, 0, 0⟩ zeroP2 zeroP2 ⟨1, 0, 0⟩ hA2_repr hD2_repr
    rw [hAD]
    dsimp [evalProd4, Poly2.mulLin, zeroP2, momX2, momX3, momX4, momX5, momX6, momX7, momX8, wOfP, rOfP, u, q]
    ring

/-- Covariance matrix `Γ` of `(W_1, W_2)` (Eq. `eq:finite-quadratic-covariance`), its exact
determinant `2 n^2 w (n - 1) d`, and quadratic-projection formula `vᵀ Γ⁻¹ v / (n t) = B_n(t)`
(Eq. `eq:finite-projection-bound`). -/
theorem quadratic_projection_covariance (n : ℕ) (p : ℝ) :
    let u := (n : ℝ) * (1 - p)
    let q := (n : ℝ) * p
    let Γ11 := 2 * u ^ 2 + u * (-2 + 3 * p)
    let Γ22 := 2 * q ^ 2 + q * (1 - 3 * p)
    let Γ12 := -(n : ℝ) * wOfP p
    configExp n p (fun ω => W1Val p ω ^ 2) = Γ11 ∧
    configExp n p (fun ω => W2Val p ω ^ 2) = Γ22 ∧
    configExp n p (fun ω => W1Val p ω * W2Val p ω) = Γ12 ∧
    Γ11 * Γ22 - Γ12 ^ 2 = 2 * (n : ℝ) ^ 2 * wOfP p * ((n : ℝ) - 1) * dOfNP n p := by
  intro u q Γ11 Γ22 Γ12
  have hW1 : ∀ b σ, W1Val p (toConfig b σ) =
      (⟨0, -1, 0, 0, 0⟩ : Poly4).eval (binX n p b) +
      (⟨1, 0, 0⟩ : Poly2).eval (binX n p b) * (AVal (toConfig b σ) ^ 2 - ((n : ℝ) - (flipCount b : ℝ))) +
      zeroP2.eval (binX n p b) * (DVal (toConfig b σ) ^ 2 - (flipCount b : ℝ)) := by
    intro b σ; unfold W1Val Poly4.eval Poly2.eval zeroP2 sOfP binX; ring
  have hW2 : ∀ b σ, W2Val p (toConfig b σ) =
      (⟨0, 1, 0, 0, 0⟩ : Poly4).eval (binX n p b) +
      zeroP2.eval (binX n p b) * (AVal (toConfig b σ) ^ 2 - ((n : ℝ) - (flipCount b : ℝ))) +
      (⟨1, 0, 0⟩ : Poly2).eval (binX n p b) * (DVal (toConfig b σ) ^ 2 - (flipCount b : ℝ)) := by
    intro b σ; unfold W2Val Poly4.eval Poly2.eval zeroP2 binX; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := configExp_centered_mul n p (W1Val p) (W1Val p)
      ⟨0, -1, 0, 0, 0⟩ ⟨0, -1, 0, 0, 0⟩ ⟨1, 0, 0⟩ zeroP2 ⟨1, 0, 0⟩ zeroP2 hW1 hW1
    have hsq : (fun ω : Config n => W1Val p ω ^ 2) = fun ω => W1Val p ω * W1Val p ω := by ext ω; ring
    rw [hsq, h]
    dsimp [evalProd4, Poly2.mulLin, zeroP2, momX2, momX3, momX4, momX5, momX6, momX7, momX8, wOfP, rOfP, Γ11, u]
    ring
  · have h := configExp_centered_mul n p (W2Val p) (W2Val p)
      ⟨0, 1, 0, 0, 0⟩ ⟨0, 1, 0, 0, 0⟩ zeroP2 ⟨1, 0, 0⟩ zeroP2 ⟨1, 0, 0⟩ hW2 hW2
    have hsq : (fun ω : Config n => W2Val p ω ^ 2) = fun ω => W2Val p ω * W2Val p ω := by ext ω; ring
    rw [hsq, h]
    dsimp [evalProd4, Poly2.mulLin, zeroP2, momX2, momX3, momX4, momX5, momX6, momX7, momX8, wOfP, rOfP, Γ22, q]
    ring
  · have h := configExp_centered_mul n p (W1Val p) (W2Val p)
      ⟨0, -1, 0, 0, 0⟩ ⟨0, 1, 0, 0, 0⟩ ⟨1, 0, 0⟩ zeroP2 zeroP2 ⟨1, 0, 0⟩ hW1 hW2
    rw [h]
    dsimp [evalProd4, Poly2.mulLin, zeroP2, momX2, momX3, momX4, momX5, momX6, momX7, momX8, wOfP, rOfP, Γ12]
    ring
  · unfold Γ11 Γ22 Γ12 u q dOfNP nuOfNP rOfP wOfP
    ring

/-- Explicit quadratic-projection formula `vᵀ Γ⁻¹ v / (n t) = B_n(t)` for `n ≥ 2` and `t > 0`
(Eq. `eq:finite-projection-bound`). -/
theorem quadratic_projection_norm_eq_Bn {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t) :
    let p := pOfTime t
    let u := (n : ℝ) * (1 - p)
    let q := (n : ℝ) * p
    let Γ11 := 2 * u ^ 2 + u * (-2 + 3 * p)
    let Γ22 := 2 * q ^ 2 + q * (1 - 3 * p)
    let Γ12 := -(n : ℝ) * wOfP p
    let v1 := -(n : ℝ) * t * rOfP p
    let v2 := (n : ℝ) * t * rOfP p
    ((Γ22 * v1 ^ 2 - 2 * Γ12 * v1 * v2 + Γ11 * v2 ^ 2) / (Γ11 * Γ22 - Γ12 ^ 2)) /
      ((n : ℝ) * t) = Bn n t := by
  intro p u q Γ11 Γ22 Γ12 v1 v2
  have hn1 : 1 ≤ n := by omega
  have hp0 := pOfTime_pos ht
  have hp1 : p < 1 / 2 := pOfTime_lt_half
  have hw := wOfP_pos hp0 (by linarith)
  have hd := dOfNP_pos hn1 hp0 hp1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_sub : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hdet : Γ11 * Γ22 - Γ12 ^ 2 = 2 * (n : ℝ) ^ 2 * wOfP p * ((n : ℝ) - 1) * dOfNP n p :=
    (quadratic_projection_covariance n p).2.2.2
  have hnum : Γ22 * v1 ^ 2 - 2 * Γ12 * v1 * v2 + Γ11 * v2 ^ 2 =
      2 * (n : ℝ) ^ 3 * t ^ 2 * rOfP p ^ 2 * ((n : ℝ) - 1) * hOfP p := by
    unfold Γ11 Γ22 Γ12 v1 v2 u q hOfP wOfP rOfP; ring
  have hBn := Bn_eq_gamma_sq hn1 ht
  have hnt_pos : 0 < (n : ℝ) * t := mul_pos hn_pos ht
  have hw0 : wOfP p ≠ 0 := ne_of_gt hw
  have hd0 : dOfNP n p ≠ 0 := ne_of_gt hd
  have hnt0 : (n : ℝ) * t ≠ 0 := ne_of_gt hnt_pos
  have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hn10 : (n : ℝ) - 1 ≠ 0 := ne_of_gt hn_sub
  rw [hnum, hdet]
  have h1 : (2 * (n : ℝ) ^ 3 * t ^ 2 * rOfP p ^ 2 * ((n : ℝ) - 1) * hOfP p) /
      (2 * (n : ℝ) ^ 2 * wOfP p * ((n : ℝ) - 1) * dOfNP n p) =
      (n : ℝ) * t * Bn n t := by
    rw [hBn]
    unfold gammaOfTime nuOfNP
    change (2 * (n : ℝ) ^ 3 * t ^ 2 * rOfP p ^ 2 * ((n : ℝ) - 1) * hOfP p) /
        (2 * (n : ℝ) ^ 2 * wOfP p * ((n : ℝ) - 1) * dOfNP n p) =
      (t * rOfP p / wOfP p) ^ 2 * ((n : ℝ) * wOfP p) * hOfP p / dOfNP n p
    field_simp
  rw [h1]
  field_simp

lemma exp_L_sq (n : ℕ) (p : ℝ) :
    configExp n p (fun ω => LVal p ω ^ 2) = nuOfNP n p * hOfP p * dOfNP n p := by
  have h := configExp_centered_mul n p (LVal p) (LVal p)
    (muL p) (muL p) (qAL p) (qDL p) (qAL p) (qDL p) (repr_L n p) (repr_L n p)
  have hsq : (fun ω : Config n => LVal p ω ^ 2) = fun ω => LVal p ω * LVal p ω := by ext ω; ring
  rw [hsq, h]
  dsimp [evalProd4, Poly2.mulLin, muL, qAL, qDL, momX2, momX3, momX4, momX5, momX6, momX7, momX8,
    nuOfNP, hOfP, dOfNP, wOfP, rOfP]
  ring

lemma exp_L_mul_H2 (n : ℕ) (p : ℝ) :
    configExp n p (fun ω => LVal p ω * H2Val p ω) = 0 := by
  have h := configExp_centered_mul n p (LVal p) (H2Val p)
    (muL p) (muH2 n p) (qAL p) (qDL p) zeroP2 zeroP2 (repr_L n p) (repr_H2 n p)
  rw [h]
  dsimp [evalProd4, Poly2.mulLin, muL, qAL, qDL, muH2, zeroP2,
    momX2, momX3, momX4, momX5, momX6, momX7, momX8, wOfP, rOfP]
  ring

lemma exp_H2_sq (n : ℕ) (p : ℝ) :
    configExp n p (fun ω => H2Val p ω ^ 2) = 2 * (n : ℝ) * ((n : ℝ) - 1) * wOfP p ^ 2 := by
  have h := configExp_centered_mul n p (H2Val p) (H2Val p)
    (muH2 n p) (muH2 n p) zeroP2 zeroP2 zeroP2 zeroP2 (repr_H2 n p) (repr_H2 n p)
  have hsq : (fun ω : Config n => H2Val p ω ^ 2) = fun ω => H2Val p ω * H2Val p ω := by ext ω; ring
  rw [hsq, h]
  dsimp [evalProd4, Poly2.mulLin, muH2, zeroP2,
    momX2, momX3, momX4, momX5, momX6, momX7, momX8, wOfP, rOfP]
  ring

/-- Helper: `LVal` depends only on the endpoint counts `(N_0, N_Δ)`. -/
private def LOfCell (n : ℕ) (p : ℝ) (i j : ℕ) : ℝ :=
  sOfP p ^ 2 * (((j : ℝ) - (i : ℝ)) ^ 2 - (n : ℝ) * p) -
    p ^ 2 * (((i : ℝ) + (j : ℝ) - (n : ℝ)) ^ 2 - (n : ℝ) * sOfP p)

private lemma LVal_eq_LOfCell {n i j : ℕ} {p : ℝ} {ω : Config n} (hω : ω ∈ cellSet n i j) :
    LVal p ω = LOfCell n p i j := by
  have h := (Finset.mem_filter.mp hω).2
  unfold LVal W1Val W2Val AVal DVal LOfCell
  rw [h.1, h.2]

/-- Orthogonal decomposition of the exact Ehrenfest endpoint information (Eqs.
`eq:finite-projection-residual` and `eq:residual-orthogonal-decomposition`):
for every `n ≥ 1` and `t > 0`,
`n t R_n(nt) = n t B_n(t) + (γ^2 r^2 / d^2) 𝔼[Ĥ_2^2]`. -/
theorem orthogonal_decomposition_Rn {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    let p := pOfTime t
    (n : ℝ) * t * ehrenfestRetained n t =
      (n : ℝ) * t * Bn n t +
        (gammaOfTime t ^ 2 * rOfP p ^ 2 / dOfNP n p ^ 2) * condSqNorm n p (H2Val p) := by
  intro p
  have hp0 := pOfTime_pos ht
  have hp1 : p < 1 / 2 := pOfTime_lt_half
  have hd_pos : 0 < dOfNP n p := dOfNP_pos hn hp0 hp1
  have hd0 : dOfNP n p ≠ 0 := ne_of_gt hd_pos
  -- Step 1: d^2 * condSqNorm X = E[L^2] - 2 r E[L * H_2] + r^2 * condSqNorm H_2
  have hcond_eq :
      dOfNP n p ^ 2 * condSqNorm n p (XVal p) =
        configExp n p (fun ω => LVal p ω ^ 2) -
        2 * rOfP p * configExp n p (fun ω => LVal p ω * H2Val p ω) +
        rOfP p ^ 2 * condSqNorm n p (H2Val p) := by
    rw [configExp_eq_sum_cellSum n p (fun ω => LVal p ω ^ 2),
        configExp_eq_sum_cellSum n p (fun ω => LVal p ω * H2Val p ω)]
    unfold condSqNorm
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i hi
    apply Finset.sum_congr rfl; intro j hj
    have hmass_pos : 0 < cellMass n p i j :=
      cellMass_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
        (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hp0 (by linarith)
    have hmass0 : cellMass n p i j ≠ 0 := ne_of_gt hmass_pos
    have hpar := parity_cell_identity n p i j
    have hL1 : cellSum n p i j (LVal p) = LOfCell n p i j * cellMass n p i j := by
      unfold cellSum cellMass
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro ω hω
      rw [LVal_eq_LOfCell hω]; ring
    have hL2 : cellSum n p i j (fun ω => LVal p ω ^ 2) =
        LOfCell n p i j ^ 2 * cellMass n p i j := by
      unfold cellSum cellMass
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro ω hω
      dsimp only
      rw [LVal_eq_LOfCell hω]; ring
    have hLH : cellSum n p i j (fun ω => LVal p ω * H2Val p ω) =
        LOfCell n p i j * cellSum n p i j (H2Val p) := by
      unfold cellSum
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro ω hω
      dsimp only
      rw [LVal_eq_LOfCell hω]; ring
    have hsq : dOfNP n p ^ 2 * (cellSum n p i j (XVal p)) ^ 2 =
        (cellSum n p i j (LVal p) - rOfP p * cellSum n p i j (H2Val p)) ^ 2 := by
      calc dOfNP n p ^ 2 * (cellSum n p i j (XVal p)) ^ 2
          = (dOfNP n p * cellSum n p i j (XVal p)) ^ 2 := by ring
        _ = (cellSum n p i j (LVal p) - rOfP p * cellSum n p i j (H2Val p)) ^ 2 := by rw [hpar]
    rw [← mul_div_assoc, hsq, hL1, hL2, hLH]
    field_simp
    ring
  rw [exp_L_sq, exp_L_mul_H2] at hcond_eq
  rw [ehrenfest_score_identity hn ht, Bn_eq_gamma_sq hn ht]
  have hX : condSqNorm n p (XVal p) =
      nuOfNP n p * hOfP p / dOfNP n p +
        rOfP p ^ 2 / dOfNP n p ^ 2 * condSqNorm n p (H2Val p) := by
    have hsimp : dOfNP n p ^ 2 * condSqNorm n p (XVal p) =
        nuOfNP n p * hOfP p * dOfNP n p + rOfP p ^ 2 * condSqNorm n p (H2Val p) := by
      linarith
    field_simp
    linarith
  change gammaOfTime t ^ 2 * condSqNorm n p (XVal p) =
    gammaOfTime t ^ 2 * nuOfNP n p * hOfP p / dOfNP n p +
      gammaOfTime t ^ 2 * rOfP p ^ 2 / dOfNP n p ^ 2 * condSqNorm n p (H2Val p)
  rw [hX]
  ring

/-! ### Exact 3-control cross-vector and Gram matrix (Appendix F, Eqs. `eq:gaussian-cross-vector`–`eq:gaussian-gram`) -/

/-- Normalized cross-vector entries `v_a = 𝔼[H_2 T_a] / κ` (Eq. `eq:gaussian-cross-vector`). -/
def gramV0 (p : ℝ) : ℝ := -rOfP p
def gramV1 (n : ℕ) (p : ℝ) : ℝ := -2 * (n : ℝ) * wOfP p + 8 * wOfP p - 1
def gramV2 (n : ℕ) (p : ℝ) : ℝ := -rOfP p * (4 * (n : ℝ) * wOfP p - 10 * wOfP p + 1)

/-- Normalized Gram matrix entries `G_{ab} = 𝔼[T_a T_b] / κ` (Eq. `eq:gaussian-gram`). -/
def gramG00 (n : ℕ) (p : ℝ) : ℝ := 2 * ((n : ℝ) * wOfP p - 4 * wOfP p + 1)
def gramG01 (n : ℕ) (p : ℝ) : ℝ := 2 * rOfP p * (2 * (n : ℝ) * wOfP p - 6 * wOfP p + 1)
def gramG02 (n : ℕ) (p : ℝ) : ℝ :=
  -2 * (10 * (n : ℝ) * wOfP p ^ 2 - 3 * (n : ℝ) * wOfP p - 24 * wOfP p ^ 2 + 10 * wOfP p - 1)
def gramG11 (n : ℕ) (p : ℝ) : ℝ :=
  2 * (2 * (n : ℝ) ^ 2 * wOfP p ^ 2 - 27 * (n : ℝ) * wOfP p ^ 2 + 5 * (n : ℝ) * wOfP p +
    54 * wOfP p ^ 2 - 16 * wOfP p + 1)
def gramG12 (n : ℕ) (p : ℝ) : ℝ :=
  2 * rOfP p * (7 * (n : ℝ) ^ 2 * wOfP p ^ 2 - 57 * (n : ℝ) * wOfP p ^ 2 + 8 * (n : ℝ) * wOfP p +
    90 * wOfP p ^ 2 - 20 * wOfP p + 1)
def gramG22 (n : ℕ) (p : ℝ) : ℝ :=
  2 * (6 * (n : ℝ) ^ 3 * wOfP p ^ 3 - 154 * (n : ℝ) ^ 2 * wOfP p ^ 3 +
    27 * (n : ℝ) ^ 2 * wOfP p ^ 2 + 772 * (n : ℝ) * wOfP p ^ 3 -
    215 * (n : ℝ) * wOfP p ^ 2 + 13 * (n : ℝ) * wOfP p -
    984 * wOfP p ^ 3 + 334 * wOfP p ^ 2 - 32 * wOfP p + 1)

/-- `κ = 𝔼[H_2^2] = 2 n (n - 1) w^2`. -/
def kappaNP (n : ℕ) (p : ℝ) : ℝ := 2 * (n : ℝ) * ((n : ℝ) - 1) * wOfP p ^ 2

theorem exp_H2_mul_T0 (n : ℕ) (p : ℝ) :
    configExp n p (fun ω => H2Val p ω * T0Val p ω) = kappaNP n p * gramV0 p := by
  rw [configExp_centered_mul n p (H2Val p) (T0Val p)
    (muH2 n p) (muT0 n p) zeroP2 zeroP2 (qAL p) (qDL p) (repr_H2 n p) (repr_T0 n p)]
  dsimp [evalProd4, Poly2.mulLin, muH2, muT0, zeroP2, qAL, qDL,
    momX2, momX3, momX4, momX5, momX6, momX7, momX8, kappaNP, gramV0, wOfP, rOfP]
  ring

theorem exp_H2_mul_T1 (n : ℕ) (p : ℝ) :
    configExp n p (fun ω => H2Val p ω * T1Val p ω) = kappaNP n p * gramV1 n p := by
  rw [configExp_centered_mul n p (H2Val p) (T1Val p)
    (muH2 n p) (muT1 n p) zeroP2 zeroP2 (qAT1 p) (qDT1 p) (repr_H2 n p) (repr_T1 n p)]
  dsimp [evalProd4, Poly2.mulLin, muH2, muT1, zeroP2, qAT1, qDT1,
    momX2, momX3, momX4, momX5, momX6, momX7, momX8, kappaNP, gramV1, wOfP, rOfP]
  ring

theorem exp_H2_mul_T2 (n : ℕ) (p : ℝ) :
    configExp n p (fun ω => H2Val p ω * T2Val p ω) = kappaNP n p * gramV2 n p := by
  rw [configExp_centered_mul n p (H2Val p) (T2Val p)
    (muH2 n p) (muT2 n p) zeroP2 zeroP2 (qAT2 n p) (qDT2 n p) (repr_H2 n p) (repr_T2 n p)]
  dsimp [evalProd4, Poly2.mulLin, muH2, muT2, zeroP2, qAT2, qDT2,
    momX2, momX3, momX4, momX5, momX6, momX7, momX8, kappaNP, gramV2, wOfP, rOfP]
  ring

theorem exp_T0_sq (n : ℕ) (p : ℝ) :
    configExp n p (fun ω => T0Val p ω * T0Val p ω) = kappaNP n p * gramG00 n p := by
  rw [configExp_centered_mul n p (T0Val p) (T0Val p)
    (muT0 n p) (muT0 n p) (qAL p) (qDL p) (qAL p) (qDL p) (repr_T0 n p) (repr_T0 n p)]
  dsimp [evalProd4, Poly2.mulLin, muT0, qAL, qDL,
    momX2, momX3, momX4, momX5, momX6, momX7, momX8, kappaNP, gramG00, wOfP, rOfP]
  ring

theorem exp_T0_T1 (n : ℕ) (p : ℝ) :
    configExp n p (fun ω => T0Val p ω * T1Val p ω) = kappaNP n p * gramG01 n p := by
  rw [configExp_centered_mul n p (T0Val p) (T1Val p)
    (muT0 n p) (muT1 n p) (qAL p) (qDL p) (qAT1 p) (qDT1 p) (repr_T0 n p) (repr_T1 n p)]
  dsimp [evalProd4, Poly2.mulLin, muT0, muT1, qAL, qDL, qAT1, qDT1,
    momX2, momX3, momX4, momX5, momX6, momX7, momX8, kappaNP, gramG01, wOfP, rOfP]
  ring

theorem exp_T0_T2 (n : ℕ) (p : ℝ) :
    configExp n p (fun ω => T0Val p ω * T2Val p ω) = kappaNP n p * gramG02 n p := by
  rw [configExp_centered_mul n p (T0Val p) (T2Val p)
    (muT0 n p) (muT2 n p) (qAL p) (qDL p) (qAT2 n p) (qDT2 n p) (repr_T0 n p) (repr_T2 n p)]
  dsimp [evalProd4, Poly2.mulLin, muT0, muT2, qAL, qDL, qAT2, qDT2,
    momX2, momX3, momX4, momX5, momX6, momX7, momX8, kappaNP, gramG02, wOfP, rOfP]
  ring

theorem exp_T1_sq (n : ℕ) (p : ℝ) :
    configExp n p (fun ω => T1Val p ω * T1Val p ω) = kappaNP n p * gramG11 n p := by
  rw [configExp_centered_mul n p (T1Val p) (T1Val p)
    (muT1 n p) (muT1 n p) (qAT1 p) (qDT1 p) (qAT1 p) (qDT1 p) (repr_T1 n p) (repr_T1 n p)]
  dsimp [evalProd4, Poly2.mulLin, muT1, qAT1, qDT1,
    momX2, momX3, momX4, momX5, momX6, momX7, momX8, kappaNP, gramG11, wOfP, rOfP]
  ring

theorem exp_T1_T2 (n : ℕ) (p : ℝ) :
    configExp n p (fun ω => T1Val p ω * T2Val p ω) = kappaNP n p * gramG12 n p := by
  rw [configExp_centered_mul n p (T1Val p) (T2Val p)
    (muT1 n p) (muT2 n p) (qAT1 p) (qDT1 p) (qAT2 n p) (qDT2 n p) (repr_T1 n p) (repr_T2 n p)]
  dsimp [evalProd4, Poly2.mulLin, muT1, muT2, qAT1, qDT1, qAT2, qDT2,
    momX2, momX3, momX4, momX5, momX6, momX7, momX8, kappaNP, gramG12, wOfP, rOfP]
  ring

theorem exp_T2_sq (n : ℕ) (p : ℝ) :
    configExp n p (fun ω => T2Val p ω * T2Val p ω) = kappaNP n p * gramG22 n p := by
  rw [configExp_centered_mul n p (T2Val p) (T2Val p)
    (muT2 n p) (muT2 n p) (qAT2 n p) (qDT2 n p) (qAT2 n p) (qDT2 n p) (repr_T2 n p) (repr_T2 n p)]
  dsimp [evalProd4, Poly2.mulLin, muT2, qAT2, qDT2,
    momX2, momX3, momX4, momX5, momX6, momX7, momX8, kappaNP, gramG22, wOfP, rOfP]
  ring

/-- Residual polynomial `𝒱_n(p)` (Eq. `eq:residual-V`). -/
def VPoly (n : ℕ) (p : ℝ) : ℝ :=
  2 * (n : ℝ) * ((n : ℝ) - 1) * wOfP p ^ 2 *
    (hOfP p ^ 2 + 4 * hOfP p * rOfP p ^ 2 +
      ((n : ℝ) - 2) * wOfP p * hOfP p + (11 * (n : ℝ) - 14) * wOfP p * rOfP p ^ 2)

/-- Exact second moment `𝔼[Z^2] = 𝒱_n(p)` (Appendix E, `finite_residual_proof.tex`). -/
theorem exp_Z_sq (n : ℕ) (p : ℝ) :
    configExp n p (fun ω => ZVal p ω ^ 2) = VPoly n p := by
  have h := configExp_centered_mul n p (ZVal p) (ZVal p)
    (muZ n p) (muZ n p) (qAZ p) (qDZ p) (qAZ p) (qDZ p) (repr_Z n p) (repr_Z n p)
  have hsq : (fun ω : Config n => ZVal p ω ^ 2) = fun ω => ZVal p ω * ZVal p ω := by ext ω; ring
  rw [hsq, h]
  dsimp [evalProd4, Poly2.mulLin, muZ, qAZ, qDZ,
    momX2, momX3, momX4, momX5, momX6, momX7, momX8, VPoly, hOfP, wOfP, rOfP]
  ring

end SampledClock

end
