import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import SampledClock.Basic

/-!
# Reaction-Count Aliases and the Alias-Depth Expansion

Formalization of Section 2 (`sec_alias.tex`) and Appendix A (`alias_cycle_details.tex`):
- Definition of a finite nonzero integer mark law, random-walk masses `rwMass`,
  multinomial weights `bCoeff`, unequal-length alias depth `IsAliasDepth`, and
  alias coefficient `aliasCoeff`.
- Theorem 2.2 (`thm:alias`): if no unequal-length alias exists then `F_p(λ) = 1`
  for all `λ > 0`; if `IsAliasDepth L h` then `h ≥ 2`, `C_p > 0`, and
  `1 - F_p(λ) = C_p λ^{h-1} + O_p(λ^h)` as `λ ↓ 0`.
- Corollary 2.3 (`cor:alias-rw`): random-walk representation of `C_p`, the `h = 2`
  linear bracket, nearest-neighbour marks (part 1), and simplex marks (part 2).
- Section 2.1 Gaussian-moment counterexample: mark laws `lawA` and `lawB` share
  zero mean and second-moment matrix `(1/3) [[2, 1], [1, 2]]`, yet `lawA` has
  alias depth `3` and coefficient `1/3`, while `lawB` has alias depth `2` and
  coefficient `1/2`.

Author: Samuil Petkov.
-/

noncomputable section

namespace SampledClock

open scoped Classical


/-! ### Finite nonzero integer mark laws and random-walk masses -/

/-- A finite mark law on `ℤ^d` with `r` nonzero integer marks and strictly positive
probabilities summing to one. Repeated marks are allowed. -/
structure MarkLaw (r d : ℕ) where
  marks : Fin r → (Fin d → ℤ)
  prob : Fin r → ℝ
  prob_pos : ∀ i, 0 < prob i
  prob_sum : ∑ i : Fin r, prob i = 1
  mark_nonzero : ∀ i, marks i ≠ 0

/-- Net displacement of a length-`k` reaction word. -/
def wordDisp {r d : ℕ} (L : MarkLaw r d) {k : ℕ} (w : Fin k → Fin r) : Fin d → ℤ :=
  fun j => ∑ t : Fin k, L.marks (w t) j

/-- Probability of a length-`k` reaction word under i.i.d. draws from `L`. -/
def wordProb {r d : ℕ} (L : MarkLaw r d) {k : ℕ} (w : Fin k → Fin r) : ℝ :=
  ∏ t : Fin k, L.prob (w t)

/-- Probability `ℙ(ζ_k = x)` that the `k`-step mark random walk lands at `x`. -/
def rwMass {r d : ℕ} (L : MarkLaw r d) (k : ℕ) (x : Fin d → ℤ) : ℝ :=
  ∑ w : Fin k → Fin r, if wordDisp L w = x then wordProb L w else 0

/-- Fibre weight `b_{x, k} = ℙ(ζ_k = x) / k!` (Eq. `eq:bk` via the multinomial theorem). -/
def bCoeff {r d : ℕ} (L : MarkLaw r d) (k : ℕ) (x : Fin d → ℤ) : ℝ :=
  rwMass L k x / (k.factorial : ℝ)

/-- Finite support `𝒵_k = {x : ℙ(ζ_k = x) > 0}` of the `k`-step mark random walk. -/
def reachableSet {r d : ℕ} (L : MarkLaw r d) (k : ℕ) : Finset (Fin d → ℤ) :=
  Finset.univ.image (wordDisp L (k := k))

/-- All displacements reachable in at most `N` steps. -/
def reachableUpTo {r d : ℕ} (L : MarkLaw r d) (N : ℕ) : Finset (Fin d → ℤ) :=
  (Finset.range (N + 1)).biUnion (reachableSet L)

lemma wordProb_pos {r d : ℕ} (L : MarkLaw r d) {k : ℕ} (w : Fin k → Fin r) :
    0 < wordProb L w := by
  unfold wordProb
  exact Finset.prod_pos fun t _ => L.prob_pos (w t)

lemma rwMass_nonneg {r d : ℕ} (L : MarkLaw r d) (k : ℕ) (x : Fin d → ℤ) :
    0 ≤ rwMass L k x := by
  unfold rwMass
  apply Finset.sum_nonneg
  intro w _
  split_ifs
  · exact le_of_lt (wordProb_pos L w)
  · exact le_rfl

lemma bCoeff_nonneg {r d : ℕ} (L : MarkLaw r d) (k : ℕ) (x : Fin d → ℤ) :
    0 ≤ bCoeff L k x := by
  unfold bCoeff
  apply div_nonneg (rwMass_nonneg L k x)
  exact Nat.cast_nonneg _

lemma sum_wordProb {r d : ℕ} (L : MarkLaw r d) (k : ℕ) :
    ∑ w : Fin k → Fin r, wordProb L w = 1 := by
  unfold wordProb
  rw [← Fintype.prod_sum (fun (_ : Fin k) (i : Fin r) => L.prob i)]
  simp [L.prob_sum]

lemma mem_reachableSet_iff_exists {r d : ℕ} (L : MarkLaw r d) (k : ℕ) (x : Fin d → ℤ) :
    x ∈ reachableSet L k ↔ ∃ w : Fin k → Fin r, wordDisp L w = x := by
  unfold reachableSet
  simp

lemma rwMass_pos_iff_mem_reachableSet {r d : ℕ} (L : MarkLaw r d) (k : ℕ) (x : Fin d → ℤ) :
    0 < rwMass L k x ↔ x ∈ reachableSet L k := by
  constructor
  · intro hpos
    by_contra hnot
    have hzero : rwMass L k x = 0 := by
      unfold rwMass
      apply Finset.sum_eq_zero
      intro w _
      split_ifs with hw
      · exfalso
        exact hnot ((mem_reachableSet_iff_exists L k x).mpr ⟨w, hw⟩)
      · rfl
    linarith
  · intro hx
    obtain ⟨w, hw⟩ := (mem_reachableSet_iff_exists L k x).mp hx
    have hterm : 0 < (if wordDisp L w = x then wordProb L w else 0) := by
      rw [if_pos hw]
      exact wordProb_pos L w
    have hle : (if wordDisp L w = x then wordProb L w else 0) ≤ rwMass L k x := by
      unfold rwMass
      apply Finset.single_le_sum
        (fun w' _ => by
          split_ifs
          · exact le_of_lt (wordProb_pos L w')
          · exact le_rfl)
        (Finset.mem_univ w)
    linarith

lemma rwMass_eq_zero_of_not_mem {r d : ℕ} (L : MarkLaw r d) (k : ℕ) {x : Fin d → ℤ}
    (hx : x ∉ reachableSet L k) : rwMass L k x = 0 := by
  have hnonneg := rwMass_nonneg L k x
  have hnotpos : ¬ 0 < rwMass L k x := fun hp =>
    hx ((rwMass_pos_iff_mem_reachableSet L k x).mp hp)
  linarith

lemma bCoeff_pos_iff_mem_reachableSet {r d : ℕ} (L : MarkLaw r d) (k : ℕ) (x : Fin d → ℤ) :
    0 < bCoeff L k x ↔ x ∈ reachableSet L k := by
  unfold bCoeff
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  constructor
  · intro h
    have hmul : 0 < rwMass L k x := by
      have := mul_pos h hfac
      rw [div_mul_cancel_pos hfac] at this
      exact this
    exact (rwMass_pos_iff_mem_reachableSet L k x).mp hmul
  · intro hx
    exact div_pos ((rwMass_pos_iff_mem_reachableSet L k x).mpr hx) hfac

lemma bCoeff_eq_zero_of_not_mem {r d : ℕ} (L : MarkLaw r d) (k : ℕ) {x : Fin d → ℤ}
    (hx : x ∉ reachableSet L k) : bCoeff L k x = 0 := by
  unfold bCoeff
  rw [rwMass_eq_zero_of_not_mem L k hx, zero_div]

lemma sum_rwMass_of_subset {r d : ℕ} (L : MarkLaw r d) (k : ℕ)
    {s : Finset (Fin d → ℤ)} (hs : reachableSet L k ⊆ s) :
    ∑ x ∈ s, rwMass L k x = 1 := by
  unfold rwMass
  rw [Finset.sum_comm]
  have hinner : ∀ w : Fin k → Fin r,
      (∑ x ∈ s, if wordDisp L w = x then wordProb L w else 0) = wordProb L w := by
    intro w
    have hmem : wordDisp L w ∈ s :=
      hs ((mem_reachableSet_iff_exists L k (wordDisp L w)).mpr ⟨w, rfl⟩)
    rw [Finset.sum_ite_eq s (wordDisp L w) (fun _ => wordProb L w), if_pos hmem]
  rw [Finset.sum_congr rfl (fun w _ => hinner w)]
  exact sum_wordProb L k

lemma sum_bCoeff_of_subset {r d : ℕ} (L : MarkLaw r d) (k : ℕ)
    {s : Finset (Fin d → ℤ)} (hs : reachableSet L k ⊆ s) :
    ∑ x ∈ s, bCoeff L k x = 1 / (k.factorial : ℝ) := by
  unfold bCoeff
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul, sum_rwMass_of_subset L k hs, one_mul]

lemma reachableSet_zero {r d : ℕ} (L : MarkLaw r d) :
    reachableSet L 0 = {0} := by
  ext x
  rw [mem_reachableSet_iff_exists, Finset.mem_singleton]
  constructor
  · rintro ⟨w, rfl⟩
    ext j
    simp [wordDisp]
  · rintro rfl
    refine ⟨Fin.elim0, ?_⟩
    ext j
    simp [wordDisp]

lemma zero_not_mem_reachableSet_one {r d : ℕ} (L : MarkLaw r d) :
    (0 : Fin d → ℤ) ∉ reachableSet L 1 := by
  rw [mem_reachableSet_iff_exists]
  rintro ⟨w, hw⟩
  apply L.mark_nonzero (w 0)
  ext j
  have hj := congrFun hw j
  simpa [wordDisp] using hj

/-! ### Unequal-length alias depth and alias coefficient -/

/-- There is an unequal-length alias whose larger length is `k`. -/
def HasUnequalAliasAt {r d : ℕ} (L : MarkLaw r d) (k : ℕ) : Prop :=
  ∃ x : Fin d → ℤ, ∃ m < k, x ∈ reachableSet L m ∧ x ∈ reachableSet L k

/-- There exists at least one unequal-length alias. -/
def HasUnequalAlias {r d : ℕ} (L : MarkLaw r d) : Prop :=
  ∃ k : ℕ, HasUnequalAliasAt L k

/-- `h` is the unequal-length alias depth of `L`: the smallest larger length among
all unequal-length fibres. -/
def IsAliasDepth {r d : ℕ} (L : MarkLaw r d) (h : ℕ) : Prop :=
  HasUnequalAliasAt L h ∧ ∀ k < h, ¬ HasUnequalAliasAt L k

lemma exists_unique_isAliasDepth {r d : ℕ} (L : MarkLaw r d) (hEx : HasUnequalAlias L) :
    ∃! h : ℕ, IsAliasDepth L h := by
  obtain ⟨k, hk⟩ := hEx
  have hex : ∃ h : ℕ, IsAliasDepth L h := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hlt : ∃ m < k, HasUnequalAliasAt L m
      · obtain ⟨m, hmk, hm⟩ := hlt
        exact ih m hmk hm
      · exact ⟨k, hk, fun m hmk hm => hlt ⟨m, hmk, hm⟩⟩
  obtain ⟨h, hh⟩ := hex
  refine ⟨h, hh, fun h' hh' => ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hh.2 h' hlt hh'.1
  · exact hh'.2 h hgt hh.1

/-- Nonzero marks exclude aliases of lengths `0` and `1`, so any finite alias depth
satisfies `h ≥ 2` (Theorem 2.2). -/
theorem alias_depth_ge_two {r d : ℕ} (L : MarkLaw r d) {h : ℕ} (hh : IsAliasDepth L h) :
    2 ≤ h := by
  obtain ⟨x, m, hmh, hxm, hxh⟩ := hh.1
  by_contra hlt
  have hle : h ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with rfl | rfl
  · omega
  · have hm0 : m = 0 := by omega
    subst hm0
    rw [reachableSet_zero, Finset.mem_singleton] at hxm
    subst hxm
    exact zero_not_mem_reachableSet_one L hxh

/-- Below the alias depth `h`, the support sets `𝒵_m` (`m < h`) are pairwise disjoint. -/
lemma reachableSet_disjoint_lt_depth {r d : ℕ} (L : MarkLaw r d) {h : ℕ}
    (hh : IsAliasDepth L h) {m₁ m₂ : ℕ} (hm₁ : m₁ < h) (hm₂ : m₂ < h)
    {x : Fin d → ℤ} (hx₁ : x ∈ reachableSet L m₁) (hx₂ : x ∈ reachableSet L m₂) :
    m₁ = m₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hh.2 m₂ hm₂ ⟨x, m₁, hlt, hx₁, hx₂⟩
  · exact hh.2 m₁ hm₁ ⟨x, m₂, hgt, hx₂, hx₁⟩

/-- Alias coefficient `C_p = ∑_{m < h} ∑_{x ∈ 𝒵_m} (h - m)^2 b_{x, h}` (Eqs. `eq:alias`
and `eq:alias-rw`). -/
def aliasCoeff {r d : ℕ} (L : MarkLaw r d) (h : ℕ) : ℝ :=
  ∑ m ∈ Finset.range h, ∑ x ∈ reachableSet L m,
    ((h - m : ℕ) : ℝ) ^ 2 * bCoeff L h x

/-- Random-walk form of the alias coefficient (Corollary 2.3, Eq. `eq:alias-rw`):
`C_p = (1 / h!) ∑_{m=0}^{h-1} (h - m)^2 ℙ(ζ_h ∈ 𝒵_m)`. -/
theorem alias_coeff_random_walk {r d : ℕ} (L : MarkLaw r d) (h : ℕ) :
    aliasCoeff L h =
      (1 / (h.factorial : ℝ)) *
        ∑ m ∈ Finset.range h, ((h - m : ℕ) : ℝ) ^ 2 *
          (∑ x ∈ reachableSet L m, rwMass L h x) := by
  unfold aliasCoeff bCoeff
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  have h1 :
      ∑ x ∈ reachableSet L m, ((h - m : ℕ) : ℝ) ^ 2 * (rwMass L h x / (h.factorial : ℝ)) =
        (1 / (h.factorial : ℝ)) * (((h - m : ℕ) : ℝ) ^ 2 *
          ∑ x ∈ reachableSet L m, rwMass L h x) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  exact h1

/-- Order-2 alias bracket (Corollary 2.3):
`C_p(2) = 2 ℙ(ζ_2 = 0) + (1/2) ℙ(ζ_2 ∈ 𝒵_1)`. -/
theorem alias_coeff_order_two {r d : ℕ} (L : MarkLaw r d) :
    aliasCoeff L 2 =
      2 * rwMass L 2 0 + (1 / 2 : ℝ) * (∑ x ∈ reachableSet L 1, rwMass L 2 x) := by
  rw [alias_coeff_random_walk]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [reachableSet_zero, Finset.sum_singleton]
  norm_num [Nat.factorial]
  ring

/-- The order-2 bracket vanishes iff there is no alias of larger length `2`. -/
theorem alias_coeff_order_two_eq_zero_iff {r d : ℕ} (L : MarkLaw r d) :
    aliasCoeff L 2 = 0 ↔ ¬ HasUnequalAliasAt L 2 := by
  rw [alias_coeff_order_two]
  have h0 : 0 ≤ rwMass L 2 0 := rwMass_nonneg L 2 0
  have h1 : 0 ≤ ∑ x ∈ reachableSet L 1, rwMass L 2 x :=
    Finset.sum_nonneg fun x _ => rwMass_nonneg L 2 x
  constructor
  · intro hzero ⟨x, m, hm2, hxm, hx2⟩
    have hm_cases : m = 0 ∨ m = 1 := by omega
    have hpos : 0 < rwMass L 2 x := (rwMass_pos_iff_mem_reachableSet L 2 x).mpr hx2
    rcases hm_cases with rfl | rfl
    · rw [reachableSet_zero, Finset.mem_singleton] at hxm
      subst hxm
      linarith
    · have hle : rwMass L 2 x ≤ ∑ y ∈ reachableSet L 1, rwMass L 2 y :=
        Finset.single_le_sum (fun y _ => rwMass_nonneg L 2 y) hxm
      linarith
  · intro hno
    have hz0 : rwMass L 2 0 = 0 := by
      apply rwMass_eq_zero_of_not_mem
      intro hmem
      apply hno
      refine ⟨0, 0, by omega, ?_, hmem⟩
      rw [reachableSet_zero]
      exact Finset.mem_singleton_self 0
    have hz1 : ∑ x ∈ reachableSet L 1, rwMass L 2 x = 0 := by
      apply Finset.sum_eq_zero
      intro x hx1
      apply rwMass_eq_zero_of_not_mem
      intro hx2
      exact hno ⟨x, 1, by omega, hx1, hx2⟩
    rw [hz0, hz1]
    norm_num

/-- Positivity of `C_p` at the alias depth `h` (Theorem 2.2). -/
theorem alias_coeff_pos {r d : ℕ} (L : MarkLaw r d) {h : ℕ} (hh : IsAliasDepth L h) :
    0 < aliasCoeff L h := by
  obtain ⟨x, m, hmh, hxm, hxh⟩ := hh.1
  have hterm_pos : 0 < ((h - m : ℕ) : ℝ) ^ 2 * bCoeff L h x := by
    have hdiff : (0 : ℝ) < ((h - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hb : 0 < bCoeff L h x := (bCoeff_pos_iff_mem_reachableSet L h x).mpr hxh
    positivity
  have hinner :
      ((h - m : ℕ) : ℝ) ^ 2 * bCoeff L h x ≤
        ∑ y ∈ reachableSet L m, ((h - m : ℕ) : ℝ) ^ 2 * bCoeff L h y :=
    Finset.single_le_sum
      (fun y _ => mul_nonneg (sq_nonneg _) (bCoeff_nonneg L h y)) hxm
  have houter :
      (∑ y ∈ reachableSet L m, ((h - m : ℕ) : ℝ) ^ 2 * bCoeff L h y) ≤ aliasCoeff L h := by
    unfold aliasCoeff
    apply Finset.single_le_sum
      (fun m' _ => Finset.sum_nonneg fun y _ => mul_nonneg (sq_nonneg _) (bCoeff_nonneg L h y))
      (Finset.mem_range.mpr hmh)
  linarith

/-! ### Truncated and full missing information for the frozen experiment -/

/-- Joint Poisson-mixture weight `e^{-λ} b_{x, k} λ^k` of `(D, K) = (x, k)`. -/
def fibreWeight {r d : ℕ} (L : MarkLaw r d) (lam : ℝ)
    (x : Fin d → ℤ) (k : ℕ) : ℝ :=
  Real.exp (-lam) * bCoeff L k x * lam ^ k

lemma fibreWeight_nonneg {r d : ℕ} (L : MarkLaw r d) {lam : ℝ} (hlam : 0 ≤ lam)
    (x : Fin d → ℤ) (k : ℕ) : 0 ≤ fibreWeight L lam x k := by
  unfold fibreWeight
  have hexp : 0 ≤ Real.exp (-lam) := le_of_lt (Real.exp_pos _)
  have hb : 0 ≤ bCoeff L k x := bCoeff_nonneg L k x
  have hpow : 0 ≤ lam ^ k := pow_nonneg hlam k
  positivity

/-- Missing information `𝔼[Var(K | D) 1_{K ≤ N}]` truncated at reaction count `K ≤ N`. -/
def truncMissingInfo {r d : ℕ} (L : MarkLaw r d) (lam : ℝ) (N : ℕ) : ℝ :=
  ∑ x ∈ reachableUpTo L N,
    unnormVar (Finset.range (N + 1)) (fibreWeight L lam x) (fun k => (k : ℝ))

lemma truncMissingInfo_nonneg {r d : ℕ} (L : MarkLaw r d) {lam : ℝ} (hlam : 0 ≤ lam)
    (N : ℕ) : 0 ≤ truncMissingInfo L lam N := by
  unfold truncMissingInfo
  apply Finset.sum_nonneg
  intro x _
  exact unnormVar_nonneg _ _ _ (fun k _ => fibreWeight_nonneg L hlam x k)

lemma reachableUpTo_mono {r d : ℕ} (L : MarkLaw r d) {M N : ℕ} (hMN : M ≤ N) :
    reachableUpTo L M ⊆ reachableUpTo L N := by
  intro x hx
  unfold reachableUpTo at hx ⊢
  rw [Finset.mem_biUnion] at hx ⊢
  obtain ⟨k, hk, hxk⟩ := hx
  exact ⟨k, Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega), hxk⟩

lemma truncMissingInfo_mono {r d : ℕ} (L : MarkLaw r d) {lam : ℝ} (hlam : 0 ≤ lam)
    {M N : ℕ} (hMN : M ≤ N) :
    truncMissingInfo L lam M ≤ truncMissingInfo L lam N := by
  unfold truncMissingInfo
  calc ∑ x ∈ reachableUpTo L M,
        unnormVar (Finset.range (M + 1)) (fibreWeight L lam x) (fun k => (k : ℝ))
      ≤ ∑ x ∈ reachableUpTo L M,
        unnormVar (Finset.range (N + 1)) (fibreWeight L lam x) (fun k => (k : ℝ)) := by
          apply Finset.sum_le_sum
          intro x _
          exact unnormVar_mono_subset
            (Finset.range_mono (by omega))
            (fibreWeight L lam x) (fun k => (k : ℝ))
            (fun k _ => fibreWeight_nonneg L hlam x k)
    _ ≤ ∑ x ∈ reachableUpTo L N,
        unnormVar (Finset.range (N + 1)) (fibreWeight L lam x) (fun k => (k : ℝ)) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (reachableUpTo_mono L hMN)
          intro x _ _
          exact unnormVar_nonneg _ _ _ (fun k _ => fibreWeight_nonneg L hlam x k)

private lemma sum_zero_pow_div_factorial (K : ℕ) :
    ∑ j ∈ Finset.range (K + 1), (0 : ℝ) ^ j / (j.factorial : ℝ) = 1 := by
  induction K with
  | zero => simp
  | succ k ihk =>
    rw [Finset.sum_range_succ, ihk]
    simp

/-- Elementary Taylor partial-sum lower bound for `Real.exp`, proved by induction via MVT. -/
private lemma sum_pow_div_factorial_le_exp (M : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∑ j ∈ Finset.range M, x ^ j / (j.factorial : ℝ) ≤ Real.exp x := by
  induction M generalizing x with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact le_of_lt (Real.exp_pos x)
  | succ M ih =>
    rcases eq_or_lt_of_le hx with rfl | hxpos
    · rw [sum_zero_pow_div_factorial M, Real.exp_zero]
    · set f : ℝ → ℝ := fun y =>
        Real.exp y - ∑ j ∈ Finset.range (M + 1), y ^ j / (j.factorial : ℝ)
      set f' : ℝ → ℝ := fun y =>
        Real.exp y - ∑ j ∈ Finset.range M, y ^ j / (j.factorial : ℝ)
      have hderiv_sum : ∀ (K : ℕ) (y : ℝ),
          HasDerivAt (fun z => ∑ j ∈ Finset.range (K + 1), z ^ j / (j.factorial : ℝ))
            (∑ j ∈ Finset.range K, y ^ j / (j.factorial : ℝ)) y := by
        intro K y
        induction K with
        | zero =>
          have hfun0 : (fun z : ℝ => ∑ j ∈ Finset.range (0 + 1), z ^ j / (j.factorial : ℝ)) =
              fun _ => (1 : ℝ) := by
            ext z; simp
          rw [hfun0]
          simp only [Finset.range_zero, Finset.sum_empty]
          exact hasDerivAt_const y (1 : ℝ)
        | succ k ihk =>
          have hterm : HasDerivAt (fun z => z ^ (k + 1) / ((k + 1).factorial : ℝ))
              (y ^ k / (k.factorial : ℝ)) y := by
            have hp : HasDerivAt (fun z : ℝ => z ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * y ^ k) y :=
              hasDerivAt_pow (k + 1) y
            have hd := hp.div_const (((k + 1).factorial : ℝ))
            refine hasDerivAt_of_eq hd ?_
            rw [Nat.factorial_succ, Nat.cast_mul]
            have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
            have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
            field_simp
          have hadd := ihk.add hterm
          have hfun : (fun z => ∑ j ∈ Finset.range (k + 2), z ^ j / (j.factorial : ℝ)) =
              (fun z => (∑ j ∈ Finset.range (k + 1), z ^ j / (j.factorial : ℝ)) +
                z ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
            ext z
            exact Finset.sum_range_succ (fun j => z ^ j / (j.factorial : ℝ)) (k + 1)
          rw [hfun]
          refine hasDerivAt_of_eq hadd ?_
          exact (Finset.sum_range_succ (fun j => y ^ j / (j.factorial : ℝ)) k).symm
      have hderiv : ∀ y : ℝ, HasDerivAt f (f' y) y :=
        fun y => (Real.hasDerivAt_exp y).sub (hderiv_sum M y)
      have hcont : ContinuousOn f (Set.Icc 0 x) :=
        fun y _ => (hderiv y).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hslope⟩ :=
        exists_hasDerivAt_eq_slope f f' hxpos hcont (fun y _ => hderiv y)
      have hf0 : f 0 = 0 := by
        dsimp [f]
        rw [sum_zero_pow_div_factorial M, Real.exp_zero, sub_self]
      have hfc_nonneg : 0 ≤ f' c := by
        dsimp [f']
        linarith [ih (le_of_lt hc.1)]
      rw [hf0, sub_zero, sub_zero] at hslope
      have hfx : 0 ≤ f x := by
        have hdiv : 0 ≤ f x / x := by linarith
        have hmul := mul_nonneg hdiv (le_of_lt hxpos)
        rw [div_mul_cancel_pos hxpos] at hmul
        exact hmul
      dsimp [f] at hfx
      linarith

/-- Uniform upper bound `truncMissingInfo L lam N ≤ lam + lam^2` (providing `BddAbove`). -/
lemma truncMissingInfo_le_lam_add_sq {r d : ℕ} (L : MarkLaw r d) {lam : ℝ} (hlam : 0 ≤ lam)
    (N : ℕ) : truncMissingInfo L lam N ≤ lam + lam ^ 2 := by
  have h1 : truncMissingInfo L lam N ≤
      ∑ x ∈ reachableUpTo L N, ∑ k ∈ Finset.range (N + 1),
        fibreWeight L lam x k * (k : ℝ) ^ 2 := by
    unfold truncMissingInfo
    apply Finset.sum_le_sum
    intro x _
    have h := unnormVar_le_sq_risk (Finset.range (N + 1)) (fibreWeight L lam x)
      (fun k => (k : ℝ)) (fun k _ => fibreWeight_nonneg L hlam x k) 0
    simpa using h
  have h2 : (∑ x ∈ reachableUpTo L N, ∑ k ∈ Finset.range (N + 1),
        fibreWeight L lam x k * (k : ℝ) ^ 2) =
      ∑ k ∈ Finset.range (N + 1),
        Real.exp (-lam) * lam ^ k * (k : ℝ) ^ 2 / (k.factorial : ℝ) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk
    have hsub : reachableSet L k ⊆ reachableUpTo L N := by
      intro x hx
      unfold reachableUpTo
      exact Finset.mem_biUnion.mpr ⟨k, hk, hx⟩
    have hfactor : ∀ x ∈ reachableUpTo L N,
        fibreWeight L lam x k * (k : ℝ) ^ 2 =
          (Real.exp (-lam) * lam ^ k * (k : ℝ) ^ 2) * bCoeff L k x := by
      intro x _; unfold fibreWeight; ring
    rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum, sum_bCoeff_of_subset L k hsub]
    ring
  have h3 : (∑ k ∈ Finset.range (N + 1),
        Real.exp (-lam) * lam ^ k * (k : ℝ) ^ 2 / (k.factorial : ℝ)) ≤ lam + lam ^ 2 := by
    have hbound : ∀ k : ℕ,
        lam ^ k * (k : ℝ) ^ 2 / (k.factorial : ℝ) =
          (if k = 0 then 0 else lam * (lam ^ (k - 1) / ((k - 1).factorial : ℝ))) +
          (if k ≤ 1 then 0 else lam ^ 2 * (lam ^ (k - 2) / ((k - 2).factorial : ℝ))) := by
      intro k
      rcases k with _ | k1
      · simp
      · rcases k1 with _ | k2
        · simp
        · simp only [Nat.succ_ne_zero, ↓reduceIte, show ¬ k2 + 1 + 1 ≤ 1 by omega]
          rw [show k2 + 1 + 1 - 1 = k2 + 1 by omega, show k2 + 1 + 1 - 2 = k2 by omega]
          have hfac1 : ((k2 + 1).factorial : ℝ) = ((k2 + 1 : ℕ) : ℝ) * (k2.factorial : ℝ) := by
            rw [Nat.factorial_succ, Nat.cast_mul]
          have hfac2 : ((k2 + 1 + 1).factorial : ℝ) =
              ((k2 + 2 : ℕ) : ℝ) * ((k2 + 1 : ℕ) : ℝ) * (k2.factorial : ℝ) := by
            rw [Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]
            push_cast; ring
          have hne0 : (k2.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k2)
          have hne1 : ((k2 + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k2)
          have hne2 : ((k2 + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (k2 + 1))
          rw [hfac2, hfac1]
          push_cast
          field_simp
          ring
    have hsum_split :
        (∑ k ∈ Finset.range (N + 1), lam ^ k * (k : ℝ) ^ 2 / (k.factorial : ℝ)) ≤
          (lam + lam ^ 2) * Real.exp lam := by
      rw [Finset.sum_congr rfl (fun k _ => hbound k), Finset.sum_add_distrib]
      have hA : (∑ k ∈ Finset.range (N + 1),
          if k = 0 then (0 : ℝ) else lam * (lam ^ (k - 1) / ((k - 1).factorial : ℝ))) ≤
          lam * Real.exp lam := by
        have heq : ∀ K : ℕ, (∑ k ∈ Finset.range (K + 1),
            if k = 0 then (0 : ℝ) else lam * (lam ^ (k - 1) / ((k - 1).factorial : ℝ))) =
            lam * ∑ j ∈ Finset.range K, lam ^ j / (j.factorial : ℝ) := by
          intro K
          induction K with
          | zero => simp
          | succ M ihM =>
            rw [Finset.sum_range_succ, ihM, Finset.sum_range_succ]
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            ring
        rw [heq N]
        exact mul_le_mul_of_nonneg_left (sum_pow_div_factorial_le_exp N hlam) hlam
      have hB : (∑ k ∈ Finset.range (N + 1),
          if k ≤ 1 then (0 : ℝ) else lam ^ 2 * (lam ^ (k - 2) / ((k - 2).factorial : ℝ))) ≤
          lam ^ 2 * Real.exp lam := by
        have heq : ∀ K : ℕ, (∑ k ∈ Finset.range (K + 1),
            if k ≤ 1 then (0 : ℝ) else lam ^ 2 * (lam ^ (k - 2) / ((k - 2).factorial : ℝ))) =
            lam ^ 2 * ∑ j ∈ Finset.range (K - 1), lam ^ j / (j.factorial : ℝ) := by
          intro K
          induction K with
          | zero => simp
          | succ M ihM =>
            rcases M with _ | M'
            · simp [Finset.sum_range_succ]
            · rw [Finset.sum_range_succ, ihM]
              simp only [show ¬ M' + 1 + 1 ≤ 1 by omega, ↓reduceIte]
              rw [show M' + 1 + 1 - 2 = M' by omega, show M' + 1 - 1 = M' by omega,
                show M' + 1 + 1 - 1 = M' + 1 by omega, Finset.sum_range_succ]
              ring
        rw [heq N]
        exact mul_le_mul_of_nonneg_left (sum_pow_div_factorial_le_exp (N - 1) hlam) (sq_nonneg lam)
      linarith
    have hpull : (∑ k ∈ Finset.range (N + 1),
          Real.exp (-lam) * lam ^ k * (k : ℝ) ^ 2 / (k.factorial : ℝ)) =
        Real.exp (-lam) *
          (∑ k ∈ Finset.range (N + 1), lam ^ k * (k : ℝ) ^ 2 / (k.factorial : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [hpull]
    have hmul := mul_le_mul_of_nonneg_left hsum_split (le_of_lt (Real.exp_pos (-lam)))
    have hcancel : Real.exp (-lam) * ((lam + lam ^ 2) * Real.exp lam) = lam + lam ^ 2 := by
      have he : Real.exp (-lam) * Real.exp lam = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      calc Real.exp (-lam) * ((lam + lam ^ 2) * Real.exp lam)
          = (lam + lam ^ 2) * (Real.exp (-lam) * Real.exp lam) := by ring
        _ = (lam + lam ^ 2) * 1 := by rw [he]
        _ = lam + lam ^ 2 := by ring
    linarith
  linarith

lemma bddAbove_truncMissingInfo {r d : ℕ} (L : MarkLaw r d) {lam : ℝ} (hlam : 0 ≤ lam) :
    BddAbove (Set.range (truncMissingInfo L lam)) :=
  ⟨lam + lam ^ 2, fun _ ⟨N, hN⟩ => hN ▸ truncMissingInfo_le_lam_add_sq L hlam N⟩

/-- Total missing reaction-count information `𝔼[Var(K | D)] = sup_N truncMissingInfo L lam N`. -/
def missingInfo {r d : ℕ} (L : MarkLaw r d) (lam : ℝ) : ℝ :=
  ⨆ N : ℕ, truncMissingInfo L lam N

/-- Retained Fisher information fraction `F_p(λ) = 1 - λ^{-1} 𝔼[Var(K | D)]` (Eq. `eq:frozen`). -/
def retainedFraction {r d : ℕ} (L : MarkLaw r d) (lam : ℝ) : ℝ :=
  1 - missingInfo L lam / lam

/-- Theorem 2.2 (no-alias case): if `L` has no unequal-length alias (`h = ∞`), then
`F_p(λ) = 1` for every `λ > 0`. -/
theorem alias_no_unequal_retained_eq_one {r d : ℕ} (L : MarkLaw r d)
    (hno : ¬ HasUnequalAlias L) {lam : ℝ} (hlam : 0 < lam) :
    retainedFraction L lam = 1 := by
  have htrunc : ∀ N : ℕ, truncMissingInfo L lam N = 0 := by
    intro N
    unfold truncMissingInfo
    apply Finset.sum_eq_zero
    intro x hx
    unfold reachableUpTo at hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨k0, hk0_mem, hxk0⟩ := hx
    have hother : ∀ k ∈ Finset.range (N + 1), k ≠ k0 → fibreWeight L lam x k = 0 := by
      intro k _ hne
      have hnotmem : x ∉ reachableSet L k := by
        intro hxk
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hno ⟨k0, x, k, hlt, hxk, hxk0⟩
        · exact hno ⟨k, x, k0, hgt, hxk0, hxk⟩
      unfold fibreWeight
      rw [bCoeff_eq_zero_of_not_mem L k hnotmem]
      ring
    unfold unnormVar
    have hsum_eq : ∀ (g : ℕ → ℝ),
        (∑ k ∈ Finset.range (N + 1), fibreWeight L lam x k * g k) =
          fibreWeight L lam x k0 * g k0 := by
      intro g
      rw [Finset.sum_eq_single k0]
      · intro k hk hne
        rw [hother k hk hne, zero_mul]
      · intro hnot; exact absurd hk0_mem hnot
    have hW : ∑ k ∈ Finset.range (N + 1), fibreWeight L lam x k = fibreWeight L lam x k0 := by
      simpa using hsum_eq (fun _ => 1)
    rw [hsum_eq (fun k => (k : ℝ) ^ 2), hsum_eq (fun k => (k : ℝ)), hW]
    have hwpos : 0 < fibreWeight L lam x k0 := by
      unfold fibreWeight
      exact mul_pos (mul_pos (Real.exp_pos _) ((bCoeff_pos_iff_mem_reachableSet L k0 x).mpr hxk0))
        (pow_pos hlam k0)
    have hw0 : fibreWeight L lam x k0 ≠ 0 := ne_of_gt hwpos
    field_simp
    ring
  have hmiss : missingInfo L lam = 0 := by
    unfold missingInfo
    apply le_antisymm
    · exact ciSup_le fun N => by rw [htrunc N]
    · have := le_ciSup (bddAbove_truncMissingInfo L (le_of_lt hlam)) 0
      rw [htrunc 0] at this
      exact this
  unfold retainedFraction
  rw [hmiss, zero_div, sub_zero]

/-! ### Exact truncation at depth `h` and uniform Poisson tail bound -/

/-- Exact formula for `truncMissingInfo L lam h` at the alias depth `h` (Appendix A). -/
lemma truncMissingInfo_at_depth {r d : ℕ} (L : MarkLaw r d) {h : ℕ}
    (hh : IsAliasDepth L h) {lam : ℝ} (hlam : 0 < lam) :
    truncMissingInfo L lam h =
      ∑ m ∈ Finset.range h, ∑ x ∈ reachableSet L m,
        if x ∈ reachableSet L h then
          Real.exp (-lam) * ((h - m : ℕ) : ℝ) ^ 2 * bCoeff L h x * lam ^ h /
            (1 + (bCoeff L h x / bCoeff L m x) * lam ^ (h - m))
        else 0 := by
  have h_part : ∀ x ∈ reachableUpTo L h,
      unnormVar (Finset.range (h + 1)) (fibreWeight L lam x) (fun k => (k : ℝ)) =
        ∑ m ∈ Finset.range h,
          if x ∈ reachableSet L m ∧ x ∈ reachableSet L h then
            Real.exp (-lam) * ((h - m : ℕ) : ℝ) ^ 2 * bCoeff L h x * lam ^ h /
              (1 + (bCoeff L h x / bCoeff L m x) * lam ^ (h - m))
          else 0 := by
    intro x hx
    by_cases hxh : x ∈ reachableSet L h
    · by_cases hlt : ∃ m < h, x ∈ reachableSet L m
      · obtain ⟨m, hmh, hxm⟩ := hlt
        have huniq : ∀ m' ∈ Finset.range h,
            (x ∈ reachableSet L m' ∧ x ∈ reachableSet L h) ↔ m' = m := by
          intro m' hm'
          constructor
          · intro ⟨hxm', _⟩
            exact reachableSet_disjoint_lt_depth L hh (Finset.mem_range.mp hm') hmh hxm' hxm
          · rintro rfl; exact ⟨hxm, hxh⟩
        have hrhs : (∑ m' ∈ Finset.range h,
            if x ∈ reachableSet L m' ∧ x ∈ reachableSet L h then
              Real.exp (-lam) * ((h - m' : ℕ) : ℝ) ^ 2 * bCoeff L h x * lam ^ h /
                (1 + (bCoeff L h x / bCoeff L m' x) * lam ^ (h - m'))
            else 0) =
            Real.exp (-lam) * ((h - m : ℕ) : ℝ) ^ 2 * bCoeff L h x * lam ^ h /
              (1 + (bCoeff L h x / bCoeff L m x) * lam ^ (h - m)) := by
          rw [Finset.sum_eq_single m]
          · rw [if_pos ⟨hxm, hxh⟩]
          · intro m' hm' hne
            rw [if_neg]
            intro hc
            exact hne ((huniq m' hm').mp hc)
          · intro hnot; exact absurd (Finset.mem_range.mpr hmh) hnot
        rw [hrhs]
        -- Only k = m and k = h have nonzero fibreWeight in range (h + 1)
        have hzero : ∀ k ∈ Finset.range (h + 1), k ≠ m → k ≠ h →
            fibreWeight L lam x k = 0 := by
          intro k hk hne1 hne2
          have hkh : k < h := by have := Finset.mem_range.mp hk; omega
          have hnot : x ∉ reachableSet L k := fun hxk =>
            hne1 (reachableSet_disjoint_lt_depth L hh hkh hmh hxk hxm)
          unfold fibreWeight
          rw [bCoeff_eq_zero_of_not_mem L k hnot]
          ring
        have hsub : ({m, h} : Finset ℕ) ⊆ Finset.range (h + 1) := by
          intro k hk
          rw [Finset.mem_insert, Finset.mem_singleton] at hk
          rw [Finset.mem_range]
          rcases hk with rfl | rfl <;> omega
        have hsum_red : ∀ (g : ℕ → ℝ),
            (∑ k ∈ Finset.range (h + 1), fibreWeight L lam x k * g k) =
              ∑ k ∈ ({m, h} : Finset ℕ), fibreWeight L lam x k * g k := by
          intro g
          symm
          apply Finset.sum_subset hsub
          intro k hk hnot
          rw [Finset.mem_insert, Finset.mem_singleton] at hnot
          have hne1 : k ≠ m := fun heq => hnot (Or.inl heq)
          have hne2 : k ≠ h := fun heq => hnot (Or.inr heq)
          rw [hzero k hk hne1 hne2, zero_mul]
        have hWred : (∑ k ∈ Finset.range (h + 1), fibreWeight L lam x k) =
            ∑ k ∈ ({m, h} : Finset ℕ), fibreWeight L lam x k := by
          simpa using hsum_red (fun _ => 1)
        have huv : unnormVar (Finset.range (h + 1)) (fibreWeight L lam x) (fun k => (k : ℝ)) =
            unnormVar ({m, h} : Finset ℕ) (fibreWeight L lam x) (fun k => (k : ℝ)) := by
          unfold unnormVar
          rw [hsum_red (fun k => (k : ℝ) ^ 2), hsum_red (fun k => (k : ℝ)), hWred]
        rw [huv]
        have hbm : 0 < bCoeff L m x := (bCoeff_pos_iff_mem_reachableSet L m x).mpr hxm
        have hbh : 0 < bCoeff L h x := (bCoeff_pos_iff_mem_reachableSet L h x).mpr hxh
        have hwm : 0 < fibreWeight L lam x m := by
          unfold fibreWeight; exact mul_pos (mul_pos (Real.exp_pos _) hbm) (pow_pos hlam m)
        have hwh : 0 < fibreWeight L lam x h := by
          unfold fibreWeight; exact mul_pos (mul_pos (Real.exp_pos _) hbh) (pow_pos hlam h)
        rw [unnormVar_pair (ne_of_lt hmh) (fibreWeight L lam x) (fun k => (k : ℝ)) (by linarith)]
        unfold fibreWeight
        have hpow : lam ^ h = lam ^ m * lam ^ (h - m) := by
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt hmh)]
        have hdiff : ((h : ℝ) - (m : ℝ)) = ((h - m : ℕ) : ℝ) := by
          rw [Nat.cast_sub (le_of_lt hmh)]
        rw [hdiff, hpow]
        have he0 : Real.exp (-lam) ≠ 0 := ne_of_gt (Real.exp_pos _)
        have hbm0 : bCoeff L m x ≠ 0 := ne_of_gt hbm
        have hlm0 : lam ^ m ≠ 0 := ne_of_gt (pow_pos hlam m)
        have hden1 : Real.exp (-lam) * bCoeff L m x * lam ^ m +
            Real.exp (-lam) * bCoeff L h x * (lam ^ m * lam ^ (h - m)) ≠ 0 := by
          have : 0 < Real.exp (-lam) * bCoeff L m x * lam ^ m +
              Real.exp (-lam) * bCoeff L h x * (lam ^ m * lam ^ (h - m)) := by
            have := Real.exp_pos (-lam)
            have := pow_pos hlam m
            have := pow_pos hlam (h - m)
            positivity
          exact ne_of_gt this
        have hden2 : 1 + bCoeff L h x / bCoeff L m x * lam ^ (h - m) ≠ 0 := by
          have : 0 < 1 + bCoeff L h x / bCoeff L m x * lam ^ (h - m) := by
            have := pow_pos hlam (h - m)
            positivity
          exact ne_of_gt this
        field_simp
      · -- Only k = h is supported
        have hrhs : (∑ m ∈ Finset.range h,
            if x ∈ reachableSet L m ∧ x ∈ reachableSet L h then
              Real.exp (-lam) * ((h - m : ℕ) : ℝ) ^ 2 * bCoeff L h x * lam ^ h /
                (1 + (bCoeff L h x / bCoeff L m x) * lam ^ (h - m))
            else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro m hm
          rw [if_neg]
          intro ⟨hxm, _⟩
          exact hlt ⟨m, Finset.mem_range.mp hm, hxm⟩
        rw [hrhs]
        have hother : ∀ k ∈ Finset.range (h + 1), k ≠ h → fibreWeight L lam x k = 0 := by
          intro k hk hne
          have hkh : k < h := by have := Finset.mem_range.mp hk; omega
          have hnot : x ∉ reachableSet L k := fun hxk => hlt ⟨k, hkh, hxk⟩
          unfold fibreWeight
          rw [bCoeff_eq_zero_of_not_mem L k hnot]
          ring
        have hsum_eq : ∀ (g : ℕ → ℝ),
            (∑ k ∈ Finset.range (h + 1), fibreWeight L lam x k * g k) =
              fibreWeight L lam x h * g h := by
          intro g
          rw [Finset.sum_eq_single h]
          · intro k hk hne; rw [hother k hk hne, zero_mul]
          · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self h)) hnot
        have hW : ∑ k ∈ Finset.range (h + 1), fibreWeight L lam x k = fibreWeight L lam x h := by
          simpa using hsum_eq (fun _ => 1)
        unfold unnormVar
        rw [hsum_eq (fun k => (k : ℝ) ^ 2), hsum_eq (fun k => (k : ℝ)), hW]
        have hwh : 0 < fibreWeight L lam x h := by
          unfold fibreWeight
          exact mul_pos (mul_pos (Real.exp_pos _) ((bCoeff_pos_iff_mem_reachableSet L h x).mpr hxh))
            (pow_pos hlam h)
        have hwh0 : fibreWeight L lam x h ≠ 0 := ne_of_gt hwh
        field_simp
        ring
    · -- x ∉ reachableSet L h: unique k0 < h
      have hrhs : (∑ m ∈ Finset.range h,
          if x ∈ reachableSet L m ∧ x ∈ reachableSet L h then
            Real.exp (-lam) * ((h - m : ℕ) : ℝ) ^ 2 * bCoeff L h x * lam ^ h /
              (1 + (bCoeff L h x / bCoeff L m x) * lam ^ (h - m))
          else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro m _
        rw [if_neg]
        intro ⟨_, hc⟩
        exact hxh hc
      rw [hrhs]
      unfold reachableUpTo at hx
      rw [Finset.mem_biUnion] at hx
      obtain ⟨k0, hk0_mem, hxk0⟩ := hx
      have hk0_lt : k0 < h := by
        have hk0_le : k0 < h + 1 := Finset.mem_range.mp hk0_mem
        by_contra hge
        have : k0 = h := by omega
        subst this
        exact hxh hxk0
      have hother : ∀ k ∈ Finset.range (h + 1), k ≠ k0 → fibreWeight L lam x k = 0 := by
        intro k hk hne
        by_cases hkh : k = h
        · subst k
          unfold fibreWeight
          rw [bCoeff_eq_zero_of_not_mem L h hxh]
          ring
        · have hklt : k < h := by have := Finset.mem_range.mp hk; omega
          have hnot : x ∉ reachableSet L k := fun hxk =>
            hne (reachableSet_disjoint_lt_depth L hh hklt hk0_lt hxk hxk0)
          unfold fibreWeight
          rw [bCoeff_eq_zero_of_not_mem L k hnot]
          ring
      have hsum_eq : ∀ (g : ℕ → ℝ),
          (∑ k ∈ Finset.range (h + 1), fibreWeight L lam x k * g k) =
            fibreWeight L lam x k0 * g k0 := by
        intro g
        rw [Finset.sum_eq_single k0]
        · intro k hk hne; rw [hother k hk hne, zero_mul]
        · intro hnot; exact absurd hk0_mem hnot
      have hW : ∑ k ∈ Finset.range (h + 1), fibreWeight L lam x k = fibreWeight L lam x k0 := by
        simpa using hsum_eq (fun _ => 1)
      unfold unnormVar
      rw [hsum_eq (fun k => (k : ℝ) ^ 2), hsum_eq (fun k => (k : ℝ)), hW]
      have hwk : 0 < fibreWeight L lam x k0 := by
        unfold fibreWeight
        exact mul_pos (mul_pos (Real.exp_pos _) ((bCoeff_pos_iff_mem_reachableSet L k0 x).mpr hxk0))
          (pow_pos hlam k0)
      have hwk0 : fibreWeight L lam x k0 ≠ 0 := ne_of_gt hwk
      field_simp
      ring
  unfold truncMissingInfo
  rw [Finset.sum_congr rfl h_part, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m hm
  have hsub : reachableSet L m ⊆ reachableUpTo L h := by
    intro x hx
    unfold reachableUpTo
    exact Finset.mem_biUnion.mpr
      ⟨m, Finset.mem_range.mpr (by have := Finset.mem_range.mp hm; omega), hx⟩
  rw [← Finset.sum_subset hsub]
  · apply Finset.sum_congr rfl
    intro x hx
    by_cases hxh : x ∈ reachableSet L h
    · rw [if_pos ⟨hx, hxh⟩, if_pos hxh]
    · rw [if_neg (fun hc => hxh hc.2), if_neg hxh]
  · intro x _ hnot
    rw [if_neg (fun hc => hnot hc.1)]

/-- Elementary geometric-series bound on the truncated Poisson tail for `0 < λ ≤ 1`. -/
private lemma poisson_tail_bound {h : ℕ} (hh : 2 ≤ h) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (N : ℕ) :
    ∑ k ∈ Finset.Icc (h + 1) N,
        Real.exp (-lam) * ((k + h : ℕ) : ℝ) ^ 2 * lam ^ k / (k.factorial : ℝ) ≤
      (2 * ((2 * h + 1 : ℕ) : ℝ) ^ 2 / ((h + 1).factorial : ℝ)) * lam ^ (h + 1) := by
  have hgeom : ∀ M : ℕ, ∑ m ∈ Finset.range M, ((1 : ℝ) / 2) ^ m ≤ 2 := by
    intro M
    have hclosed : ∀ K : ℕ, ∑ m ∈ Finset.range K, ((1 : ℝ) / 2) ^ m = 2 - 2 * ((1 : ℝ) / 2) ^ K := by
      intro K
      induction K with
      | zero => simp
      | succ K ihK =>
        rw [Finset.sum_range_succ, ihK]
        ring
    rw [hclosed M]
    have hp : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ M := by positivity
    linarith
  have hratio : ∀ m : ℕ,
      (((h + 1 + m + h : ℕ) : ℝ) ^ 2 / ((h + 1 + m).factorial : ℝ)) ≤
        (((2 * h + 1 : ℕ) : ℝ) ^ 2 / ((h + 1).factorial : ℝ)) * ((1 : ℝ) / 2) ^ m := by
    intro m
    induction m with
    | zero =>
      simp only [add_zero, pow_zero, mul_one]
      have : h + 1 + h = 2 * h + 1 := by omega
      rw [this]
    | succ m ihm =>
      have hstep :
          (((h + 1 + (m + 1) + h : ℕ) : ℝ) ^ 2 / ((h + 1 + (m + 1)).factorial : ℝ)) ≤
            (((h + 1 + m + h : ℕ) : ℝ) ^ 2 / ((h + 1 + m).factorial : ℝ)) * ((1 : ℝ) / 2) := by
        set A : ℕ := h + 1 + m + h
        set B : ℕ := h + 1 + m
        have hA5 : (5 : ℝ) ≤ (A : ℝ) := by
          have : 5 ≤ A := by omega
          exact_mod_cast this
        have hB3 : (3 : ℝ) ≤ (B : ℝ) := by
          have : 3 ≤ B := by omega
          exact_mod_cast this
        have hAs : ((h + 1 + (m + 1) + h : ℕ) : ℝ) = (A : ℝ) + 1 := by
          have : h + 1 + (m + 1) + h = A + 1 := by omega
          rw [this, Nat.cast_add, Nat.cast_one]
        have hBs : ((h + 1 + (m + 1)).factorial : ℝ) =
            ((B : ℝ) + 1) * (B.factorial : ℝ) := by
          have : h + 1 + (m + 1) = B + 1 := by omega
          rw [this, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        rw [hAs, hBs]
        have hBf : (0 : ℝ) < (B.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos B)
        have hB1 : (0 : ℝ) < (B : ℝ) + 1 := by linarith
        apply div_le_of_le_mul_pos (mul_pos hB1 hBf)
        have hmul :
            (A : ℝ) ^ 2 / (B.factorial : ℝ) * (1 / 2) * (((B : ℝ) + 1) * (B.factorial : ℝ)) =
              (A : ℝ) ^ 2 * ((B : ℝ) + 1) / 2 := by
          have hBf0 : (B.factorial : ℝ) ≠ 0 := ne_of_gt hBf
          field_simp
        rw [hmul]
        -- Need (A + 1)^2 ≤ A^2 * (B + 1) / 2, which holds since B + 1 ≥ 4 and (A+1)^2 ≤ 2 A^2 for A ≥ 5
        nlinarith
      calc (((h + 1 + (m + 1) + h : ℕ) : ℝ) ^ 2 / ((h + 1 + (m + 1)).factorial : ℝ))
          ≤ (((h + 1 + m + h : ℕ) : ℝ) ^ 2 / ((h + 1 + m).factorial : ℝ)) * (1 / 2) := hstep
        _ ≤ ((((2 * h + 1 : ℕ) : ℝ) ^ 2 / ((h + 1).factorial : ℝ)) * ((1 : ℝ) / 2) ^ m) * (1 / 2) :=
            mul_le_mul_of_nonneg_right ihm (by norm_num)
        _ = (((2 * h + 1 : ℕ) : ℝ) ^ 2 / ((h + 1).factorial : ℝ)) * ((1 : ℝ) / 2) ^ (m + 1) := by
            rw [pow_succ]
            ring
  have hterm_le : ∀ k ∈ Finset.Icc (h + 1) N,
      Real.exp (-lam) * ((k + h : ℕ) : ℝ) ^ 2 * lam ^ k / (k.factorial : ℝ) ≤
        (((2 * h + 1 : ℕ) : ℝ) ^ 2 / ((h + 1).factorial : ℝ)) * lam ^ (h + 1) *
          ((1 : ℝ) / 2) ^ (k - (h + 1)) := by
    intro k hk
    have hk_ge : h + 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hexp_le : Real.exp (-lam) ≤ 1 := by
      have : Real.exp (-lam) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    have hpow_le : lam ^ k ≤ lam ^ (h + 1) := by
      rw [show k = (h + 1) + (k - (h + 1)) by omega, pow_add]
      have h1 : lam ^ (k - (h + 1)) ≤ 1 := pow_le_one₀ (le_of_lt hlam0) hlam1
      have h2 : 0 ≤ lam ^ (h + 1) := pow_nonneg (le_of_lt hlam0) _
      nlinarith
    have hkm : k = h + 1 + (k - (h + 1)) := by omega
    have hfac_bound : ((k + h : ℕ) : ℝ) ^ 2 / (k.factorial : ℝ) ≤
        (((2 * h + 1 : ℕ) : ℝ) ^ 2 / ((h + 1).factorial : ℝ)) * ((1 : ℝ) / 2) ^ (k - (h + 1)) := by
      conv_lhs => rw [hkm]
      exact hratio (k - (h + 1))
    have hrew : Real.exp (-lam) * ((k + h : ℕ) : ℝ) ^ 2 * lam ^ k / (k.factorial : ℝ) =
        Real.exp (-lam) * lam ^ k * (((k + h : ℕ) : ℝ) ^ 2 / (k.factorial : ℝ)) := by ring
    rw [hrew]
    have hnn1 : 0 ≤ Real.exp (-lam) * lam ^ k :=
      mul_nonneg (le_of_lt (Real.exp_pos _)) (pow_nonneg (le_of_lt hlam0) k)
    have hnn2 : 0 ≤ ((k + h : ℕ) : ℝ) ^ 2 / (k.factorial : ℝ) :=
      div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
    have hprod1 : Real.exp (-lam) * lam ^ k ≤ lam ^ (h + 1) := by
      calc Real.exp (-lam) * lam ^ k
          ≤ 1 * lam ^ k := mul_le_mul_of_nonneg_right hexp_le (pow_nonneg (le_of_lt hlam0) k)
        _ = lam ^ k := one_mul _
        _ ≤ lam ^ (h + 1) := hpow_le
    calc Real.exp (-lam) * lam ^ k * (((k + h : ℕ) : ℝ) ^ 2 / (k.factorial : ℝ))
        ≤ lam ^ (h + 1) * (((k + h : ℕ) : ℝ) ^ 2 / (k.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_right hprod1 hnn2
      _ ≤ lam ^ (h + 1) *
          ((((2 * h + 1 : ℕ) : ℝ) ^ 2 / ((h + 1).factorial : ℝ)) * ((1 : ℝ) / 2) ^ (k - (h + 1))) :=
          mul_le_mul_of_nonneg_left hfac_bound (pow_nonneg (le_of_lt hlam0) _)
      _ = (((2 * h + 1 : ℕ) : ℝ) ^ 2 / ((h + 1).factorial : ℝ)) * lam ^ (h + 1) *
          ((1 : ℝ) / 2) ^ (k - (h + 1)) := by ring
  calc ∑ k ∈ Finset.Icc (h + 1) N,
        Real.exp (-lam) * ((k + h : ℕ) : ℝ) ^ 2 * lam ^ k / (k.factorial : ℝ)
      ≤ ∑ k ∈ Finset.Icc (h + 1) N,
        (((2 * h + 1 : ℕ) : ℝ) ^ 2 / ((h + 1).factorial : ℝ)) * lam ^ (h + 1) *
          ((1 : ℝ) / 2) ^ (k - (h + 1)) := Finset.sum_le_sum hterm_le
    _ = (((2 * h + 1 : ℕ) : ℝ) ^ 2 / ((h + 1).factorial : ℝ)) * lam ^ (h + 1) *
        ∑ k ∈ Finset.Icc (h + 1) N, ((1 : ℝ) / 2) ^ (k - (h + 1)) := by
          rw [← Finset.mul_sum]
    _ ≤ (((2 * h + 1 : ℕ) : ℝ) ^ 2 / ((h + 1).factorial : ℝ)) * lam ^ (h + 1) * 2 := by
          apply mul_le_mul_of_nonneg_left
          · by_cases hle : h + 1 ≤ N
            · have hshift : ∑ k ∈ Finset.Icc (h + 1) N, ((1 : ℝ) / 2) ^ (k - (h + 1)) =
                  ∑ m ∈ Finset.range (N - h), ((1 : ℝ) / 2) ^ m := by
                refine Finset.sum_bij (fun k _ => k - (h + 1)) ?_ ?_ ?_ ?_
                · intro k hk
                  rw [Finset.mem_Icc] at hk
                  rw [Finset.mem_range]
                  omega
                · intro k1 hk1 k2 hk2 heq
                  rw [Finset.mem_Icc] at hk1 hk2
                  omega
                · intro m hm
                  rw [Finset.mem_range] at hm
                  refine ⟨m + (h + 1), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
                · intro k _; rfl
              rw [hshift]
              exact hgeom (N - h)
            · have hempty : Finset.Icc (h + 1) N = ∅ := Finset.Icc_eq_empty (by omega)
              rw [hempty, Finset.sum_empty]
              norm_num
          · positivity
    _ = (2 * ((2 * h + 1 : ℕ) : ℝ) ^ 2 / ((h + 1).factorial : ℝ)) * lam ^ (h + 1) := by ring

/-- Upper risk comparison between `truncMissingInfo L lam N` and `truncMissingInfo L lam h`
(Appendix A truncated-predictor argument). -/
lemma truncMissingInfo_le_depth_add_tail {r d : ℕ} (L : MarkLaw r d) {h : ℕ}
    (hh : 2 ≤ h) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) {N : ℕ} (hN : h ≤ N) :
    truncMissingInfo L lam N ≤
      truncMissingInfo L lam h +
        (2 * ((2 * h + 1 : ℕ) : ℝ) ^ 2 / ((h + 1).factorial : ℝ)) * lam ^ (h + 1) := by
  let c : (Fin d → ℤ) → ℝ := fun x =>
    if 0 < ∑ k ∈ Finset.range (h + 1), fibreWeight L lam x k then
      (∑ k ∈ Finset.range (h + 1), fibreWeight L lam x k * (k : ℝ)) /
        (∑ k ∈ Finset.range (h + 1), fibreWeight L lam x k)
    else 0
  have hc_bounds : ∀ x, 0 ≤ c x ∧ c x ≤ (h : ℝ) := by
    intro x
    dsimp [c]
    split_ifs with hpos
    · constructor
      · apply div_nonneg _ (le_of_lt hpos)
        exact Finset.sum_nonneg fun k _ =>
          mul_nonneg (fibreWeight_nonneg L (le_of_lt hlam0) x k) (Nat.cast_nonneg k)
      · apply div_le_of_le_mul_pos hpos
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro k hk
        have hkh : (k : ℝ) ≤ (h : ℝ) := by
          have : k ≤ h := by have := Finset.mem_range.mp hk; omega
          exact_mod_cast this
        have hw := fibreWeight_nonneg L (le_of_lt hlam0) x k
        nlinarith
    · exact ⟨le_rfl, Nat.cast_nonneg h⟩
  have hsplit_range : ∀ (x : Fin d → ℤ) (g : ℕ → ℝ),
      ∑ k ∈ Finset.range (N + 1), g k =
        (∑ k ∈ Finset.range (h + 1), g k) + ∑ k ∈ Finset.Icc (h + 1) N, g k := by
    intro x g
    have hdisj : Disjoint (Finset.range (h + 1)) (Finset.Icc (h + 1) N) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      rw [Finset.mem_range] at hk1
      rw [Finset.mem_Icc] at hk2
      omega
    have hunion : Finset.range (h + 1) ∪ Finset.Icc (h + 1) N = Finset.range (N + 1) := by
      ext k
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]
      omega
    rw [← hunion, Finset.sum_union hdisj]
  have hcell : ∀ x ∈ reachableUpTo L N,
      unnormVar (Finset.range (N + 1)) (fibreWeight L lam x) (fun k => (k : ℝ)) ≤
        (if x ∈ reachableUpTo L h then
            unnormVar (Finset.range (h + 1)) (fibreWeight L lam x) (fun k => (k : ℝ))
          else 0) +
          ∑ k ∈ Finset.Icc (h + 1) N, fibreWeight L lam x k * ((k + h : ℕ) : ℝ) ^ 2 := by
    intro x _
    calc unnormVar (Finset.range (N + 1)) (fibreWeight L lam x) (fun k => (k : ℝ))
        ≤ ∑ k ∈ Finset.range (N + 1), fibreWeight L lam x k * ((k : ℝ) - c x) ^ 2 :=
          unnormVar_le_sq_risk _ _ _ (fun k _ => fibreWeight_nonneg L (le_of_lt hlam0) x k) (c x)
      _ = (∑ k ∈ Finset.range (h + 1), fibreWeight L lam x k * ((k : ℝ) - c x) ^ 2) +
          ∑ k ∈ Finset.Icc (h + 1) N, fibreWeight L lam x k * ((k : ℝ) - c x) ^ 2 :=
          hsplit_range x _
      _ ≤ (if x ∈ reachableUpTo L h then
              unnormVar (Finset.range (h + 1)) (fibreWeight L lam x) (fun k => (k : ℝ))
            else 0) +
          ∑ k ∈ Finset.Icc (h + 1) N, fibreWeight L lam x k * ((k + h : ℕ) : ℝ) ^ 2 := by
            apply add_le_add
            · by_cases hxh : x ∈ reachableUpTo L h
              · rw [if_pos hxh]
                have hpos : 0 < ∑ k ∈ Finset.range (h + 1), fibreWeight L lam x k := by
                  unfold reachableUpTo at hxh
                  rw [Finset.mem_biUnion] at hxh
                  obtain ⟨k0, hk0, hxk0⟩ := hxh
                  have hw0 : 0 < fibreWeight L lam x k0 := by
                    unfold fibreWeight
                    exact mul_pos
                      (mul_pos (Real.exp_pos _) ((bCoeff_pos_iff_mem_reachableSet L k0 x).mpr hxk0))
                      (pow_pos hlam0 k0)
                  have hle := Finset.single_le_sum
                    (fun k _ => fibreWeight_nonneg L (le_of_lt hlam0) x k) hk0
                  linarith
                have hc_eq : c x =
                    (∑ k ∈ Finset.range (h + 1), fibreWeight L lam x k * (k : ℝ)) /
                      (∑ k ∈ Finset.range (h + 1), fibreWeight L lam x k) := by
                  dsimp [c]; rw [if_pos hpos]
                rw [hc_eq, sq_risk_at_mean_eq_unnormVar _ _ _ hpos]
              · rw [if_neg hxh]
                have hzero : ∑ k ∈ Finset.range (h + 1),
                    fibreWeight L lam x k * ((k : ℝ) - c x) ^ 2 = 0 := by
                  apply Finset.sum_eq_zero
                  intro k hk
                  have hnot : x ∉ reachableSet L k := fun hxk =>
                    hxh (Finset.mem_biUnion.mpr ⟨k, hk, hxk⟩)
                  unfold fibreWeight
                  rw [bCoeff_eq_zero_of_not_mem L k hnot]
                  ring
                rw [hzero]
            · apply Finset.sum_le_sum
              intro k _
              have hcb := hc_bounds x
              have hsq : ((k : ℝ) - c x) ^ 2 ≤ ((k + h : ℕ) : ℝ) ^ 2 := by
                rw [Nat.cast_add]
                have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
                have hh_nn : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
                have h1 : 0 ≤ ((k : ℝ) + (h : ℝ)) - ((k : ℝ) - c x) := by linarith
                have h2 : 0 ≤ ((k : ℝ) + (h : ℝ)) + ((k : ℝ) - c x) := by linarith
                nlinarith
              exact mul_le_mul_of_nonneg_left hsq (fibreWeight_nonneg L (le_of_lt hlam0) x k)
  have hsum := Finset.sum_le_sum hcell
  rw [Finset.sum_add_distrib] at hsum
  have hfirst : (∑ x ∈ reachableUpTo L N,
      if x ∈ reachableUpTo L h then
        unnormVar (Finset.range (h + 1)) (fibreWeight L lam x) (fun k => (k : ℝ))
      else 0) = truncMissingInfo L lam h := by
    rw [← Finset.sum_filter]
    have hfilt : (reachableUpTo L N).filter (fun x => x ∈ reachableUpTo L h) =
        reachableUpTo L h := by
      ext x
      simp only [Finset.mem_filter]
      exact ⟨fun h1 => h1.2, fun h1 => ⟨reachableUpTo_mono L hN h1, h1⟩⟩
    rw [hfilt]
    rfl
  have hsecond : (∑ x ∈ reachableUpTo L N, ∑ k ∈ Finset.Icc (h + 1) N,
        fibreWeight L lam x k * ((k + h : ℕ) : ℝ) ^ 2) =
      ∑ k ∈ Finset.Icc (h + 1) N,
        Real.exp (-lam) * ((k + h : ℕ) : ℝ) ^ 2 * lam ^ k / (k.factorial : ℝ) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk
    have hsub : reachableSet L k ⊆ reachableUpTo L N := by
      intro x hx
      unfold reachableUpTo
      exact Finset.mem_biUnion.mpr
        ⟨k, Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hk).2; omega), hx⟩
    have hfac : ∀ x ∈ reachableUpTo L N,
        fibreWeight L lam x k * ((k + h : ℕ) : ℝ) ^ 2 =
          (Real.exp (-lam) * ((k + h : ℕ) : ℝ) ^ 2 * lam ^ k) * bCoeff L k x := by
      intro x _; unfold fibreWeight; ring
    rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum, sum_bCoeff_of_subset L k hsub]
    ring
  rw [hfirst, hsecond] at hsum
  have htail := poisson_tail_bound hh hlam0 hlam1 N
  unfold truncMissingInfo at hsum ⊢
  linarith

/-- Theorem 2.2 (`thm:alias`, explicit quantitative `O_p(λ^h)` remainder):
if `IsAliasDepth L h`, then there exists a constant `K` depending only on `L` such that
`|1 - F_p(λ) - C_p λ^{h-1}| ≤ K λ^h` for all `0 < λ ≤ 1`. -/
theorem alias_depth_expansion_bound {r d : ℕ} (L : MarkLaw r d) {h : ℕ}
    (hh : IsAliasDepth L h) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ lam : ℝ, 0 < lam → lam ≤ 1 →
      |(1 - retainedFraction L lam) - aliasCoeff L h * lam ^ (h - 1)| ≤ K * lam ^ h := by
  have hh2 : 2 ≤ h := alias_depth_ge_two L hh
  -- Explicit constant controlling the truncation error from 1 - e^{-λ}/(1 + r λ^{h-m})
  let R : ℝ := ∑ m ∈ Finset.range h, ∑ x ∈ reachableSet L m,
    if x ∈ reachableSet L h then
      ((h - m : ℕ) : ℝ) ^ 2 * bCoeff L h x * (1 + bCoeff L h x / bCoeff L m x)
    else 0
  let T : ℝ := 2 * ((2 * h + 1 : ℕ) : ℝ) ^ 2 / ((h + 1).factorial : ℝ)
  refine ⟨R + T, ?_, ?_⟩
  · have hR : 0 ≤ R := by
      apply Finset.sum_nonneg; intro m _
      apply Finset.sum_nonneg; intro x _
      split_ifs with hxh
      · have hbm : 0 ≤ bCoeff L m x := bCoeff_nonneg L m x
        have hbh : 0 ≤ bCoeff L h x := bCoeff_nonneg L h x
        positivity
      · exact le_rfl
    have hT : 0 ≤ T := by positivity
    linarith
  · intro lam hlam0 hlam1
    -- Express 1 - retainedFraction L lam = missingInfo L lam / lam
    have hsub_id : 1 - retainedFraction L lam = missingInfo L lam / lam := by
      unfold retainedFraction; ring
    rw [hsub_id]
    -- Lower bound: truncMissingInfo L lam h ≤ missingInfo L lam
    have hlow_miss : truncMissingInfo L lam h ≤ missingInfo L lam :=
      le_ciSup (bddAbove_truncMissingInfo L (le_of_lt hlam0)) h
    -- Upper bound: missingInfo L lam ≤ truncMissingInfo L lam h + T * lam ^ (h + 1)
    have hup_miss : missingInfo L lam ≤ truncMissingInfo L lam h + T * lam ^ (h + 1) := by
      apply ciSup_le
      intro N
      by_cases hNh : h ≤ N
      · exact truncMissingInfo_le_depth_add_tail L hh2 hlam0 hlam1 hNh
      · have hle : truncMissingInfo L lam N ≤ truncMissingInfo L lam h :=
          truncMissingInfo_mono L (le_of_lt hlam0) (by omega)
        have hTnn : 0 ≤ T * lam ^ (h + 1) := by
          have : 0 ≤ T := by positivity
          have : 0 ≤ lam ^ (h + 1) := pow_nonneg (le_of_lt hlam0) _
          positivity
        linarith
    -- Compare truncMissingInfo L lam h with aliasCoeff L h * lam ^ h
    have htrunc_le : truncMissingInfo L lam h ≤ aliasCoeff L h * lam ^ h := by
      rw [truncMissingInfo_at_depth L hh hlam0]
      unfold aliasCoeff
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro m hm
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro x hx
      by_cases hxh : x ∈ reachableSet L h
      · rw [if_pos hxh]
        have hbm : 0 < bCoeff L m x := (bCoeff_pos_iff_mem_reachableSet L m x).mpr hx
        have hbh : 0 < bCoeff L h x := (bCoeff_pos_iff_mem_reachableSet L h x).mpr hxh
        have hden : 1 ≤ 1 + bCoeff L h x / bCoeff L m x * lam ^ (h - m) := by
          have := pow_pos hlam0 (h - m)
          have : 0 ≤ bCoeff L h x / bCoeff L m x * lam ^ (h - m) := by positivity
          linarith
        have hden_pos : 0 < 1 + bCoeff L h x / bCoeff L m x * lam ^ (h - m) := by linarith
        have hexp : Real.exp (-lam) ≤ 1 := le_of_lt (Real.exp_lt_one_iff.mpr (by linarith))
        apply div_le_of_le_mul_pos hden_pos
        have hnum_nn : 0 ≤ ((h - m : ℕ) : ℝ) ^ 2 * bCoeff L h x * lam ^ h := by
          have := pow_nonneg (le_of_lt hlam0) h
          positivity
        nlinarith
      · rw [if_neg hxh, bCoeff_eq_zero_of_not_mem L h hxh]
        simp
    have htrunc_ge : aliasCoeff L h * lam ^ h - R * lam ^ (h + 1) ≤ truncMissingInfo L lam h := by
      rw [truncMissingInfo_at_depth L hh hlam0]
      unfold aliasCoeff
      have hdiff_sum :
          (∑ m ∈ Finset.range h, ∑ x ∈ reachableSet L m,
              ((h - m : ℕ) : ℝ) ^ 2 * bCoeff L h x) * lam ^ h -
            (∑ m ∈ Finset.range h, ∑ x ∈ reachableSet L m,
              if x ∈ reachableSet L h then
                Real.exp (-lam) * ((h - m : ℕ) : ℝ) ^ 2 * bCoeff L h x * lam ^ h /
                  (1 + (bCoeff L h x / bCoeff L m x) * lam ^ (h - m))
              else 0) ≤ R * lam ^ (h + 1) := by
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
        apply Finset.sum_le_sum
        intro m hm
        have hmh : m < h := Finset.mem_range.mp hm
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
        apply Finset.sum_le_sum
        intro x hx
        by_cases hxh : x ∈ reachableSet L h
        · rw [if_pos hxh, if_pos hxh]
          have hbm : 0 < bCoeff L m x := (bCoeff_pos_iff_mem_reachableSet L m x).mpr hx
          have hbh : 0 < bCoeff L h x := (bCoeff_pos_iff_mem_reachableSet L h x).mpr hxh
          set r_ratio := bCoeff L h x / bCoeff L m x
          have hr_pos : 0 < r_ratio := div_pos hbh hbm
          have hpow_le : lam ^ (h - m) ≤ lam := by
            have h1 : 1 ≤ h - m := by omega
            rw [show h - m = 1 + (h - m - 1) by omega, pow_add, pow_one]
            have hpow1 : lam ^ (h - m - 1) ≤ 1 := pow_le_one₀ (le_of_lt hlam0) hlam1
            nlinarith
          have hexp_ge : 1 - lam ≤ Real.exp (-lam) := one_sub_le_exp_neg lam
          have hden_pos : 0 < 1 + r_ratio * lam ^ (h - m) := by
            have := pow_pos hlam0 (h - m)
            positivity
          -- 1 - exp(-lam) / (1 + r * lam^(h-m)) ≤ (1 + r) * lam
          have hfrac_gap :
              1 - Real.exp (-lam) / (1 + r_ratio * lam ^ (h - m)) ≤ (1 + r_ratio) * lam := by
            have h1 : 1 - Real.exp (-lam) / (1 + r_ratio * lam ^ (h - m)) =
                (1 + r_ratio * lam ^ (h - m) - Real.exp (-lam)) / (1 + r_ratio * lam ^ (h - m)) := by
              have hd0 : 1 + r_ratio * lam ^ (h - m) ≠ 0 := ne_of_gt hden_pos
              field_simp
            rw [h1]
            apply div_le_of_le_mul_pos hden_pos
            have hnum : 1 + r_ratio * lam ^ (h - m) - Real.exp (-lam) ≤ (1 + r_ratio) * lam := by
              nlinarith
            have hge1 : 1 ≤ 1 + r_ratio * lam ^ (h - m) := by
              have := pow_pos hlam0 (h - m)
              nlinarith
            have hnn : 0 ≤ (1 + r_ratio) * lam := by positivity
            nlinarith
          have hfactor :
              ((h - m : ℕ) : ℝ) ^ 2 * bCoeff L h x * lam ^ h -
                Real.exp (-lam) * ((h - m : ℕ) : ℝ) ^ 2 * bCoeff L h x * lam ^ h /
                  (1 + r_ratio * lam ^ (h - m)) =
              ((h - m : ℕ) : ℝ) ^ 2 * bCoeff L h x * lam ^ h *
                (1 - Real.exp (-lam) / (1 + r_ratio * lam ^ (h - m))) := by
            ring
          rw [hfactor]
          have hnn : 0 ≤ ((h - m : ℕ) : ℝ) ^ 2 * bCoeff L h x * lam ^ h := by
            have := pow_nonneg (le_of_lt hlam0) h
            positivity
          have hmul := mul_le_mul_of_nonneg_left hfrac_gap hnn
          have hrhs :
              ((h - m : ℕ) : ℝ) ^ 2 * bCoeff L h x * lam ^ h * ((1 + r_ratio) * lam) =
                ((h - m : ℕ) : ℝ) ^ 2 * bCoeff L h x * (1 + r_ratio) * lam ^ (h + 1) := by
            rw [pow_succ]
            ring
          linarith
        · rw [if_neg hxh, if_neg hxh, bCoeff_eq_zero_of_not_mem L h hxh]
          simp
      linarith
    -- Combine bounds and divide by lam > 0
    have hTnn : 0 ≤ T * lam ^ (h + 1) := by
      have : 0 ≤ T := by positivity
      have : 0 ≤ lam ^ (h + 1) := pow_nonneg (le_of_lt hlam0) _
      positivity
    have hRnn : 0 ≤ R * lam ^ (h + 1) := by
      have hR : 0 ≤ R := by
        apply Finset.sum_nonneg; intro m _
        apply Finset.sum_nonneg; intro x _
        split_ifs with hxh
        · have := bCoeff_nonneg L m x
          have := bCoeff_nonneg L h x
          positivity
        · exact le_rfl
      have : 0 ≤ lam ^ (h + 1) := pow_nonneg (le_of_lt hlam0) _
      positivity
    have hlow_all : aliasCoeff L h * lam ^ h - (R + T) * lam ^ (h + 1) ≤ missingInfo L lam := by
      linarith
    have hup_all : missingInfo L lam ≤ aliasCoeff L h * lam ^ h + (R + T) * lam ^ (h + 1) := by
      linarith
    have hpow1 : lam ^ h = lam ^ (h - 1) * lam := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have hpow2 : lam ^ (h + 1) = lam ^ h * lam := pow_succ lam h
    rw [abs_le]
    constructor
    · have h1 : (aliasCoeff L h * lam ^ (h - 1) - (R + T) * lam ^ h) * lam ≤ missingInfo L lam := by
        calc (aliasCoeff L h * lam ^ (h - 1) - (R + T) * lam ^ h) * lam
            = aliasCoeff L h * (lam ^ (h - 1) * lam) - (R + T) * (lam ^ h * lam) := by ring
          _ = aliasCoeff L h * lam ^ h - (R + T) * lam ^ (h + 1) := by rw [← hpow1, ← hpow2]
          _ ≤ missingInfo L lam := hlow_all
      have h2 := le_div_of_mul_le_pos hlam0 h1
      linarith
    · have h1 : missingInfo L lam ≤ (aliasCoeff L h * lam ^ (h - 1) + (R + T) * lam ^ h) * lam := by
        calc missingInfo L lam
            ≤ aliasCoeff L h * lam ^ h + (R + T) * lam ^ (h + 1) := hup_all
          _ = aliasCoeff L h * (lam ^ (h - 1) * lam) + (R + T) * (lam ^ h * lam) := by
                rw [hpow2, ← hpow1]
          _ = (aliasCoeff L h * lam ^ (h - 1) + (R + T) * lam ^ h) * lam := by ring
      have h2 := div_le_of_le_mul_pos hlam0 h1
      linarith

/-- Theorem 2.2 (`thm:alias`, limit form):
`(1 - F_p(λ)) / λ^{h - 1} → C_p` as `λ ↓ 0`. -/
theorem alias_depth_expansion_tendsto {r d : ℕ} (L : MarkLaw r d) {h : ℕ}
    (hh : IsAliasDepth L h) :
    Filter.Tendsto (fun lam : ℝ => (1 - retainedFraction L lam) / lam ^ (h - 1))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (aliasCoeff L h)) := by
  have hh2 : 2 ≤ h := alias_depth_ge_two L hh
  obtain ⟨K, hK0, hbound⟩ := alias_depth_expansion_bound L hh
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  refine ⟨min 1 (ε / (K + 1)), ?_, ?_⟩
  · exact lt_min one_pos (div_pos hε (by linarith))
  · intro lam hlam_pos hdist
    rw [Set.mem_Ioi] at hlam_pos
    rw [Real.dist_eq, sub_zero, abs_of_pos hlam_pos] at hdist
    have hlam1 : lam ≤ 1 := le_of_lt (lt_of_lt_of_le hdist (min_le_left _ _))
    have hlam_eps : lam < ε / (K + 1) := lt_of_lt_of_le hdist (min_le_right _ _)
    have hpow_pos : 0 < lam ^ (h - 1) := pow_pos hlam_pos (h - 1)
    have hb := hbound lam hlam_pos hlam1
    have hpow_eq : lam ^ h = lam * lam ^ (h - 1) := by
      conv_lhs => rw [show h = (h - 1) + 1 by omega]
      rw [pow_succ]
      ring
    rw [Real.dist_eq]
    have hrew : (1 - retainedFraction L lam) / lam ^ (h - 1) - aliasCoeff L h =
        ((1 - retainedFraction L lam) - aliasCoeff L h * lam ^ (h - 1)) / lam ^ (h - 1) := by
      have hp0 : lam ^ (h - 1) ≠ 0 := ne_of_gt hpow_pos
      field_simp
    rw [hrew, abs_div, abs_of_pos hpow_pos]
    apply div_lt_of_lt_mul_pos hpow_pos
    have hKlam : K * lam < ε := by
      have h1 : (K + 1) * lam < ε := by
        have hmul := mul_lt_mul_of_pos_left hlam_eps (show (0 : ℝ) < K + 1 by linarith)
        have hc : (K + 1) * (ε / (K + 1)) = ε := by
          have : K + 1 ≠ 0 := by linarith
          field_simp
        linarith
      nlinarith
    calc |(1 - retainedFraction L lam) - aliasCoeff L h * lam ^ (h - 1)|
        ≤ K * lam ^ h := hb
      _ = (K * lam) * lam ^ (h - 1) := by rw [hpow_eq]; ring
      _ < ε * lam ^ (h - 1) := mul_lt_mul_of_pos_right hKlam hpow_pos

/-! ### Corollary 2.3 (1): Nearest-neighbour marks `± e_j` -/

/-- Standard integer basis vector `e_j ∈ ℤ^d`. -/
def stdBasis (d : ℕ) (j : Fin d) : Fin d → ℤ :=
  fun i => if i = j then 1 else 0

/-- A mark law has nearest-neighbour marks if every mark is `± e_j` for some coordinate `j`. -/
def IsNearestNeighbour {r d : ℕ} (L : MarkLaw r d) : Prop :=
  ∀ i : Fin r, ∃ j : Fin d, L.marks i = stdBasis d j ∨ L.marks i = -stdBasis d j

/-- Corollary 2.3 (1), opposite-pair case: if a nearest-neighbour mark law contains
at least one opposite pair `ν_{i₁} + ν_{i₂} = 0`, then `h = 2` and
`C_p = 2 ∑_{ν_{i₁} + ν_{i₂} = 0} p_{i₁} p_{i₂}` (which equals `4 ∑_j p_j^+ p_j^-`
when each `± e_j` appears once). -/
theorem alias_nearest_neighbour_opposite {r d : ℕ} (L : MarkLaw r d)
    (hNN : IsNearestNeighbour L) (hopp : ∃ i₁ i₂ : Fin r, L.marks i₁ + L.marks i₂ = 0) :
    IsAliasDepth L 2 ∧
      aliasCoeff L 2 =
        2 * ∑ i₁ : Fin r, ∑ i₂ : Fin r,
          if L.marks i₁ + L.marks i₂ = 0 then L.prob i₁ * L.prob i₂ else 0 := by
  -- Helper: coordinate sum of a length-k nearest-neighbour word has the same parity as k
  have hparity : ∀ (k : ℕ) (w : Fin k → Fin r),
      (∑ j : Fin d, wordDisp L w j) % 2 = (k : ℤ) % 2 := by
    intro k w
    have hswap : (∑ j : Fin d, wordDisp L w j) = ∑ t : Fin k, ∑ j : Fin d, L.marks (w t) j := by
      unfold wordDisp
      exact Finset.sum_comm
    rw [hswap]
    have hstep : ∀ i : Fin r, (∑ j : Fin d, L.marks i j) = 1 ∨
        (∑ j : Fin d, L.marks i j) = -1 := by
      intro i
      obtain ⟨j0, hj0 | hj0⟩ := hNN i
      · left
        rw [hj0]
        unfold stdBasis
        simp
      · right
        rw [hj0]
        unfold stdBasis
        simp
    have hdiff : ∀ t : Fin k, ∃ c : ℤ, (∑ j : Fin d, L.marks (w t) j) = 1 + 2 * c := by
      intro t
      rcases hstep (w t) with h1 | hm1
      · exact ⟨0, by omega⟩
      · exact ⟨-1, by omega⟩
    choose c hc using hdiff
    have hsum : (∑ t : Fin k, ∑ j : Fin d, L.marks (w t) j) =
        (k : ℤ) + 2 * ∑ t : Fin k, c t := by
      rw [Finset.sum_congr rfl (fun t _ => hc t), Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum]
      simp
    rw [hsum]
    omega
  -- No length-2 word can land in reachableSet L 1 (even vs odd coordinate sum!)
  have hno12 : ∀ x ∈ reachableSet L 1, x ∉ reachableSet L 2 := by
    intro x hx1 hx2
    obtain ⟨w1, hw1⟩ := (mem_reachableSet_iff_exists L 1 x).mp hx1
    obtain ⟨w2, hw2⟩ := (mem_reachableSet_iff_exists L 2 x).mp hx2
    have hp1 := hparity 1 w1
    have hp2 := hparity 2 w2
    rw [hw1] at hp1
    rw [hw2] at hp2
    omega
  -- Construct a length-2 return to 0 from the opposite pair
  have h0in2 : (0 : Fin d → ℤ) ∈ reachableSet L 2 := by
    obtain ⟨i₁, i₂, hi⟩ := hopp
    rw [mem_reachableSet_iff_exists]
    refine ⟨![i₁, i₂], ?_⟩
    ext j
    have hj := congrFun hi j
    simpa [wordDisp, Fin.sum_univ_two] using hj
  have hdepth : IsAliasDepth L 2 := by
    refine ⟨⟨0, 0, by omega, by rw [reachableSet_zero]; exact Finset.mem_singleton_self 0, h0in2⟩, ?_⟩
    intro k hk ⟨x, m, hmk, hxm, hxk⟩
    have hle1 : k ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with rfl | rfl
    · omega
    · have hm0 : m = 0 := by omega
      subst hm0
      rw [reachableSet_zero, Finset.mem_singleton] at hxm
      subst hxm
      exact zero_not_mem_reachableSet_one L hxk
  refine ⟨hdepth, ?_⟩
  rw [alias_coeff_order_two]
  have hsum1 : ∑ x ∈ reachableSet L 1, rwMass L 2 x = 0 :=
    Finset.sum_eq_zero fun x hx1 => rwMass_eq_zero_of_not_mem L 2 (hno12 x hx1)
  rw [hsum1, mul_zero, add_zero]
  congr 1
  -- Expand rwMass L 2 0 as a double sum over Fin r × Fin r
  unfold rwMass
  let e : (Fin r × Fin r) ≃ (Fin 2 → Fin r) :=
    { toFun := fun p => ![p.1, p.2]
      invFun := fun w => (w 0, w 1)
      left_inv := fun ⟨a, b⟩ => rfl
      right_inv := fun w => by ext t; fin_cases t <;> rfl }
  rw [← Fintype.sum_equiv e
      (fun p => if L.marks p.1 + L.marks p.2 = 0 then L.prob p.1 * L.prob p.2 else 0)
      (fun w => if wordDisp L w = 0 then wordProb L w else 0)]
  · rw [Fintype.sum_prod_type]
  · intro p
    have hdisp : wordDisp L (e p) = L.marks p.1 + L.marks p.2 := by
      ext j
      simp [e, wordDisp, Fin.sum_univ_two]
    have hprob : wordProb L (e p) = L.prob p.1 * L.prob p.2 := by
      simp [e, wordProb, Fin.prod_univ_two]
    rw [hdisp, hprob]

/-- Corollary 2.3 (1), no-opposite-pair case: if a nearest-neighbour mark law has
no opposite pair `ν_{i₁} + ν_{i₂} = 0`, then no unequal-length alias exists (`h = ∞`). -/
theorem alias_nearest_neighbour_no_opposite {r d : ℕ} (L : MarkLaw r d)
    (hNN : IsNearestNeighbour L) (hno : ∀ i₁ i₂ : Fin r, L.marks i₁ + L.marks i₂ ≠ 0) :
    ¬ HasUnequalAlias L := by
  -- Assign a fixed sign s_j ∈ {+1, -1} to each coordinate j matching any mark in that coordinate
  let s : Fin d → ℤ := fun j =>
    if ∃ i : Fin r, L.marks i = -stdBasis d j then -1 else 1
  have hinner_one : ∀ i : Fin r, ∑ j : Fin d, s j * L.marks i j = 1 := by
    intro i
    obtain ⟨j0, hj0 | hj0⟩ := hNN i
    · have hnotneg : ¬ ∃ i' : Fin r, L.marks i' = -stdBasis d j0 := by
        rintro ⟨i', hi'⟩
        apply hno i i'
        rw [hj0, hi']
        simp
      have hs : s j0 = 1 := by dsimp [s]; rw [if_neg hnotneg]
      rw [hj0]
      have hterm : ∀ j : Fin d, s j * stdBasis d j0 j = if j = j0 then 1 else 0 := by
        intro j
        by_cases hj : j = j0
        · subst hj; simp [stdBasis, hs]
        · simp [stdBasis, hj]
      rw [Finset.sum_congr rfl (fun j _ => hterm j)]
      simp
    · have hhasneg : ∃ i' : Fin r, L.marks i' = -stdBasis d j0 := ⟨i, hj0⟩
      have hs : s j0 = -1 := by dsimp [s]; rw [if_pos hhasneg]
      rw [hj0]
      have hterm : ∀ j : Fin d, s j * (-stdBasis d j0) j = if j = j0 then 1 else 0 := by
        intro j
        by_cases hj : j = j0
        · subst hj; simp [stdBasis, hs]
        · simp [stdBasis, hj]
      rw [Finset.sum_congr rfl (fun j _ => hterm j)]
      simp
  have hlen : ∀ (k : ℕ) (w : Fin k → Fin r), ∑ j : Fin d, s j * wordDisp L w j = (k : ℤ) := by
    intro k w
    unfold wordDisp
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun t _ => hinner_one (w t))]
    simp
  rintro ⟨k, x, m, hmk, hxm, hxk⟩
  obtain ⟨wm, hwm⟩ := (mem_reachableSet_iff_exists L m x).mp hxm
  obtain ⟨wk, hwk⟩ := (mem_reachableSet_iff_exists L k x).mp hxk
  have h1 := hlen m wm
  have h2 := hlen k wk
  rw [hwm] at h1
  rw [hwk] at h2
  omega

/-! ### Corollary 2.3 (2): Simplex marks in `ℤ^d` -/

/-- Simplex mark vectors in `ℤ^d`: index `0` is `-(e_1 + ⋯ + e_d)`, and index
`j.succ` is the standard basis vector `e_j`. -/
def simplexMarks (d : ℕ) : Fin (d + 1) → (Fin d → ℤ)
  | ⟨0, _⟩ => fun _ => -1
  | ⟨j + 1, hj⟩ => fun i => if i.val = j then 1 else 0

/-- The simplex mark law on `ℤ^d` (`d ≥ 1`) with probabilities `p : Fin (d + 1) → ℝ`. -/
def simplexLaw (d : ℕ) (hd : 1 ≤ d) (p : Fin (d + 1) → ℝ)
    (hpos : ∀ i, 0 < p i) (hsum : ∑ i : Fin (d + 1), p i = 1) : MarkLaw (d + 1) d where
  marks := simplexMarks d
  prob := p
  prob_pos := hpos
  prob_sum := hsum
  mark_nonzero := by
    intro i hzero
    rcases i with ⟨i, hi⟩
    cases i with
    | zero =>
      have h0 := congrFun hzero ⟨0, by omega⟩
      simp [simplexMarks] at h0
    | succ j =>
      have hj := congrFun hzero ⟨j, by omega⟩
      simp [simplexMarks] at hj

/-- Count of occurrences of mark `i` in a word `w`. -/
def markCount {r k : ℕ} (w : Fin k → Fin r) (i : Fin r) : ℕ :=
  (Finset.univ.filter fun t : Fin k => w t = i).card

lemma sum_markCount {r k : ℕ} (w : Fin k → Fin r) :
    ∑ i : Fin r, markCount w i = k := by
  unfold markCount
  have h := Finset.card_eq_sum_card_fiberwise (f := w) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)
  simpa using h.symm

lemma simplex_wordDisp_eq {d : ℕ} (hd : 1 ≤ d) (p : Fin (d + 1) → ℝ)
    (hpos : ∀ i, 0 < p i) (hsum : ∑ i, p i = 1)
    {k : ℕ} (w : Fin k → Fin (d + 1)) (j : Fin d) :
    wordDisp (simplexLaw d hd p hpos hsum) w j =
      (markCount w j.succ : ℤ) - (markCount w 0 : ℤ) := by
  unfold wordDisp simplexLaw markCount
  have hterm : ∀ t : Fin k,
      simplexMarks d (w t) j =
        (if w t = j.succ then (1 : ℤ) else 0) - (if w t = 0 then (1 : ℤ) else 0) := by
    intro t
    cases hwt : w t using Fin.cases with
    | zero =>
      have hne : (0 : Fin (d + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
      rw [show simplexMarks d 0 j = -1 from rfl]
      simp [hne]
    | succ i =>
      have hne0 : i.succ ≠ (0 : Fin (d + 1)) := Fin.succ_ne_zero i
      rw [show simplexMarks d i.succ j = if j.val = i.val then 1 else 0 from rfl]
      simp only [hne0, ↓reduceIte, sub_zero, Fin.succ_inj]
      by_cases hij : i = j
      · subst hij; simp
      · have hv : j.val ≠ i.val := fun hv => hij (Fin.ext hv.symm)
        simp [hv, hij]
  rw [Finset.sum_congr rfl (fun t _ => hterm t), Finset.sum_sub_distrib]
  simp [Finset.sum_boole]

/-- Corollary 2.3 (2): for the simplex marks `e_1, …, e_d, -(e_1 + ⋯ + e_d)` in `ℤ^d`
(`d ≥ 1`) with positive probabilities `p_0, …, p_d`, the alias depth is `d + 1` and
`C_p = (d + 1)^2 ∏_{i=0}^d p_i`. -/
theorem alias_simplex (d : ℕ) (hd : 1 ≤ d) (p : Fin (d + 1) → ℝ)
    (hpos : ∀ i, 0 < p i) (hsum : ∑ i : Fin (d + 1), p i = 1) :
    IsAliasDepth (simplexLaw d hd p hpos hsum) (d + 1) ∧
      aliasCoeff (simplexLaw d hd p hpos hsum) (d + 1) =
        ((d + 1 : ℕ) : ℝ) ^ 2 * ∏ i : Fin (d + 1), p i := by
  set L := simplexLaw d hd p hpos hsum
  -- Key integer-kernel lemma: two words with the same displacement differ in length by a
  -- multiple of (d + 1)
  have hkernel : ∀ {m k : ℕ} (wm : Fin m → Fin (d + 1)) (wk : Fin k → Fin (d + 1)),
      wordDisp L wm = wordDisp L wk →
      (k : ℤ) - (m : ℤ) = ((d + 1 : ℕ) : ℤ) * ((markCount wk 0 : ℤ) - (markCount wm 0 : ℤ)) := by
    intro m k wm wk hdisp
    have hcoord : ∀ j : Fin d,
        (markCount wk j.succ : ℤ) - (markCount wm j.succ : ℤ) =
          (markCount wk 0 : ℤ) - (markCount wm 0 : ℤ) := by
      intro j
      have h1 := simplex_wordDisp_eq hd p hpos hsum wm j
      have h2 := simplex_wordDisp_eq hd p hpos hsum wk j
      have heq := congrFun hdisp j
      change wordDisp L wm j = wordDisp L wk j at heq
      linarith
    have hsum_m : (m : ℤ) = (markCount wm 0 : ℤ) + ∑ j : Fin d, (markCount wm j.succ : ℤ) := by
      have hm := sum_markCount wm
      rw [Fin.sum_univ_succ] at hm
      exact_mod_cast hm.symm
    have hsum_k : (k : ℤ) = (markCount wk 0 : ℤ) + ∑ j : Fin d, (markCount wk j.succ : ℤ) := by
      have hk := sum_markCount wk
      rw [Fin.sum_univ_succ] at hk
      exact_mod_cast hk.symm
    have hdiff : (k : ℤ) - (m : ℤ) =
        ((markCount wk 0 : ℤ) - (markCount wm 0 : ℤ)) +
          ∑ j : Fin d, ((markCount wk j.succ : ℤ) - (markCount wm j.succ : ℤ)) := by
      rw [hsum_k, hsum_m, Finset.sum_sub_distrib]
      ring
    rw [hdiff, Finset.sum_congr rfl (fun j _ => hcoord j), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin]
    push_cast
    ring
  -- Any unequal-length alias with m < k forces k - m ≥ d + 1, hence k ≥ d + 1
  have hgap : ∀ {m k : ℕ} {x : Fin d → ℤ}, m < k →
      x ∈ reachableSet L m → x ∈ reachableSet L k → d + 1 ≤ k - m := by
    intro m k x hmk hxm hxk
    obtain ⟨wm, hwm⟩ := (mem_reachableSet_iff_exists L m x).mp hxm
    obtain ⟨wk, hwk⟩ := (mem_reachableSet_iff_exists L k x).mp hxk
    have hk := hkernel wm wk (hwm.trans hwk.symm)
    have hpos_diff : (0 : ℤ) < (k : ℤ) - (m : ℤ) := by omega
    have hc_pos : (0 : ℤ) < (markCount wk 0 : ℤ) - (markCount wm 0 : ℤ) := by
      have hd1 : (0 : ℤ) < ((d + 1 : ℕ) : ℤ) := by omega
      nlinarith
    have hc_ge1 : (1 : ℤ) ≤ (markCount wk 0 : ℤ) - (markCount wm 0 : ℤ) := by omega
    have hkm : ((d + 1 : ℕ) : ℤ) ≤ (k : ℤ) - (m : ℤ) := by nlinarith
    omega
  -- Witness of length d + 1 returning to 0: the identity word id : Fin (d + 1) → Fin (d + 1)
  have h0in : (0 : Fin d → ℤ) ∈ reachableSet L (d + 1) := by
    rw [mem_reachableSet_iff_exists]
    refine ⟨id, ?_⟩
    ext j
    rw [simplex_wordDisp_eq hd p hpos hsum id j]
    have hc : ∀ i : Fin (d + 1), markCount (id : Fin (d + 1) → Fin (d + 1)) i = 1 := by
      intro i
      unfold markCount
      simp only [id_eq]
      have hfilt : (Finset.univ.filter fun t : Fin (d + 1) => t = i) = {i} := by
        ext t; simp
      rw [hfilt, Finset.card_singleton]
    simp [hc]
  have hdepth : IsAliasDepth L (d + 1) := by
    refine ⟨⟨0, 0, by omega, by rw [reachableSet_zero]; exact Finset.mem_singleton_self 0, h0in⟩, ?_⟩
    intro k hk ⟨x, m, hmk, hxm, hxk⟩
    have := hgap hmk hxm hxk
    omega
  refine ⟨hdepth, ?_⟩
  -- For m < d + 1 and x ∈ reachableSet L m ∩ reachableSet L (d + 1), we must have m = 0 and x = 0
  rw [alias_coeff_random_walk]
  have hzero_m : ∀ m ∈ Finset.range (d + 1), m ≠ 0 →
      ((d + 1 - m : ℕ) : ℝ) ^ 2 * (∑ x ∈ reachableSet L m, rwMass L (d + 1) x) = 0 := by
    intro m hm hm0
    have hsum0 : ∑ x ∈ reachableSet L m, rwMass L (d + 1) x = 0 := by
      apply Finset.sum_eq_zero
      intro x hxm
      apply rwMass_eq_zero_of_not_mem
      intro hxk
      have hmd : m < d + 1 := Finset.mem_range.mp hm
      have := hgap hmd hxm hxk
      omega
    rw [hsum0, mul_zero]
  rw [Finset.sum_eq_single 0]
  · rw [reachableSet_zero, Finset.sum_singleton, Nat.sub_zero]
    -- Compute rwMass L (d + 1) 0 = (d + 1)! * ∏ i, p i
    have hrw : rwMass L (d + 1) 0 = ((d + 1).factorial : ℝ) * ∏ i : Fin (d + 1), p i := by
      unfold rwMass
      -- A word w : Fin (d+1) → Fin (d+1) has wordDisp L w = 0 iff w is bijective
      have hbij_iff : ∀ w : Fin (d + 1) → Fin (d + 1),
          wordDisp L w = 0 ↔ Function.Bijective w := by
        intro w
        constructor
        · intro hdisp
          have hceq : ∀ j : Fin d, markCount w j.succ = markCount w 0 := by
            intro j
            have hj := congrFun hdisp j
            rw [simplex_wordDisp_eq hd p hpos hsum w j] at hj
            simp only [Pi.zero_apply] at hj
            omega
          have htot := sum_markCount w
          rw [Fin.sum_univ_succ] at htot
          have hsum_succ : ∑ j : Fin d, markCount w j.succ = d * markCount w 0 := by
            rw [Finset.sum_congr rfl (fun j _ => hceq j), Finset.sum_const,
              Finset.card_univ, Fintype.card_fin]
            simp
          rw [hsum_succ] at htot
          have hmul : (d + 1) * markCount w 0 = (d + 1) * 1 := by linarith
          have hc0 : markCount w 0 = 1 :=
            Nat.eq_of_mul_eq_mul_left (Nat.succ_pos d) hmul
          have hcall : ∀ i : Fin (d + 1), markCount w i = 1 := by
            intro i
            cases i using Fin.cases with
            | zero => exact hc0
            | succ j => rw [hceq j, hc0]
          have hsurj : Function.Surjective w := by
            intro i
            have hne : (Finset.univ.filter fun t : Fin (d + 1) => w t = i).Nonempty := by
              rw [Finset.nonempty_iff_ne_empty]
              intro hemp
              have hcard := hcall i
              unfold markCount at hcard
              rw [hemp, Finset.card_empty] at hcard
              omega
            obtain ⟨t, ht⟩ := hne
            exact ⟨t, (Finset.mem_filter.mp ht).2⟩
          exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
        · intro hbij
          have hcall : ∀ i : Fin (d + 1), markCount w i = 1 := by
            intro i
            obtain ⟨t0, ht0⟩ := hbij.2 i
            unfold markCount
            have hfilt : (Finset.univ.filter fun t : Fin (d + 1) => w t = i) = {t0} := by
              ext t
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              exact ⟨fun h => hbij.1 (h.trans ht0.symm), fun h => h ▸ ht0⟩
            rw [hfilt, Finset.card_singleton]
          ext j
          rw [simplex_wordDisp_eq hd p hpos hsum w j, hcall j.succ, hcall 0]
          simp
      -- Restrict sum to bijective functions, which correspond bijectively to Equiv.Perm (Fin (d+1))
      have hsum_perm :
          (∑ w : Fin (d + 1) → Fin (d + 1),
            if wordDisp L w = 0 then wordProb L w else 0) =
          ∑ σ : Equiv.Perm (Fin (d + 1)), ∏ i : Fin (d + 1), p i := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun w hw => Equiv.ofBijective w ((hbij_iff w).mp (Finset.mem_filter.mp hw).2))
          (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro w1 _ w2 _ heq
          funext t
          exact congrFun (congrArg Equiv.toFun heq) t
        · intro σ _
          refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hbij_iff σ).mpr σ.bijective⟩, ?_⟩
          ext t
          rfl
        · intro w hw
          have hbij := (hbij_iff w).mp (Finset.mem_filter.mp hw).2
          unfold wordProb
          exact Fintype.prod_equiv (Equiv.ofBijective w hbij) (fun t => p (w t)) p (fun _ => rfl)
      rw [hsum_perm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      simp
    rw [hrw]
    have hfac0 : ((d + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d + 1))
    field_simp
  · intro m hm hm0
    exact hzero_m m hm hm0
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos d)) hnot

/-! ### Section 2.1: Identical Gaussian moments do not fix the exponent -/

/-- Mean vector of a mark law `L` in coordinate `j`. -/
def markMean {r d : ℕ} (L : MarkLaw r d) (j : Fin d) : ℝ :=
  ∑ i : Fin r, L.prob i * (L.marks i j : ℝ)

/-- Second-moment (covariance, when mean is zero) entry `C_{j,k} = ∑_i p_i ν_{i,j} ν_{i,k}`. -/
def markSecondMoment {r d : ℕ} (L : MarkLaw r d) (j k : Fin d) : ℝ :=
  ∑ i : Fin r, L.prob i * (L.marks i j : ℝ) * (L.marks i k : ℝ)

/-- Law A from Section 2.1: marks `(-1,-1), (1,0), (0,1)` with uniform probability `1/3`
(identical to `simplexLaw 2` with uniform probability). -/
def lawA : MarkLaw 3 2 :=
  simplexLaw 2 (by omega) (fun _ => (1 : ℝ) / 3)
    (fun _ => by norm_num)
    (by simp)

/-- First coordinate of the six marks of Law B. -/
def lawBX (i : Fin 6) : ℤ :=
  match i.val with
  | 0 => 1
  | 1 => 0
  | 2 => -1
  | 3 => -1
  | 4 => 0
  | _ => 1

/-- Second coordinate of the six marks of Law B. -/
def lawBY (i : Fin 6) : ℤ :=
  match i.val with
  | 0 => 0
  | 1 => 1
  | 2 => -1
  | 3 => 0
  | 4 => -1
  | _ => 1

/-- Law B from Section 2.1: `±(1,0), ±(0,1), ±(-1,-1)` with uniform probability `1/6`. -/
def lawBMarks (i : Fin 6) : Fin 2 → ℤ := ![lawBX i, lawBY i]

def lawB : MarkLaw 6 2 where
  marks := lawBMarks
  prob := fun _ => (1 : ℝ) / 6
  prob_pos := fun _ => by norm_num
  prob_sum := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num
  mark_nonzero := by
    intro i h0
    fin_cases i
    · have := congrFun h0 0; simp [lawBMarks, lawBX] at this
    · have := congrFun h0 1; simp [lawBMarks, lawBY] at this
    · have := congrFun h0 0; simp [lawBMarks, lawBX] at this
    · have := congrFun h0 0; simp [lawBMarks, lawBX] at this
    · have := congrFun h0 1; simp [lawBMarks, lawBY] at this
    · have := congrFun h0 0; simp [lawBMarks, lawBX] at this

/-- Both `lawA` and `lawB` have zero mean. -/
theorem lawA_lawB_zero_mean :
    (∀ j : Fin 2, markMean lawA j = 0) ∧ (∀ j : Fin 2, markMean lawB j = 0) := by
  constructor
  · intro j
    fin_cases j <;>
    · unfold markMean lawA simplexLaw
      simp [Fin.sum_univ_three, simplexMarks]
  · intro j
    fin_cases j <;>
    · unfold markMean lawB
      simp [Fin.sum_univ_succ, lawBMarks, lawBX, lawBY]

/-- Both `lawA` and `lawB` share the exact second-moment matrix `(1/3) [[2, 1], [1, 2]]`. -/
theorem lawA_lawB_same_covariance :
    (∀ j k : Fin 2, markSecondMoment lawA j k = if j = k then 2 / 3 else 1 / 3) ∧
    (∀ j k : Fin 2, markSecondMoment lawB j k = if j = k then 2 / 3 else 1 / 3) := by
  constructor
  · intro j k
    fin_cases j <;> fin_cases k <;>
    · unfold markSecondMoment lawA simplexLaw
      simp [Fin.sum_univ_three, simplexMarks]
      try norm_num
  · intro j k
    fin_cases j <;> fin_cases k <;>
    · unfold markSecondMoment lawB
      simp [Fin.sum_univ_succ, lawBMarks, lawBX, lawBY]
      norm_num

/-- Law A has alias depth `3` and alias coefficient `C_A = 1/3` (Eq. `eq:GaussianCounterexample`). -/
theorem lawA_alias_depth_and_coeff :
    IsAliasDepth lawA 3 ∧ aliasCoeff lawA 3 = 1 / 3 := by
  have h := alias_simplex 2 (by omega) (fun _ => (1 : ℝ) / 3)
    (fun _ => by norm_num) (by simp)
  refine ⟨h.1, ?_⟩
  have h2 : aliasCoeff lawA 3 = ((2 + 1 : ℕ) : ℝ) ^ 2 * ∏ _ : Fin 3, ((1 : ℝ) / 3) := h.2
  rw [h2]
  simp [Fin.prod_univ_three]
  norm_num

/-- Law B has alias depth `2` and alias coefficient `C_B = 1/2` (Eq. `eq:GaussianCounterexample`). -/
theorem lawB_alias_depth_and_coeff :
    IsAliasDepth lawB 2 ∧ aliasCoeff lawB 2 = 1 / 2 := by
  have hrw2 : ∀ a b : ℤ,
      rwMass lawB 2 ![a, b] =
        ∑ i₁ : Fin 6, ∑ i₂ : Fin 6,
          if lawBX i₁ + lawBX i₂ = a ∧ lawBY i₁ + lawBY i₂ = b
          then ((1 : ℝ) / 36) else 0 := by
    intro a b
    unfold rwMass
    let e : (Fin 6 × Fin 6) ≃ (Fin 2 → Fin 6) :=
      { toFun := fun p => ![p.1, p.2]
        invFun := fun w => (w 0, w 1)
        left_inv := fun ⟨x, y⟩ => rfl
        right_inv := fun w => by ext t; fin_cases t <;> rfl }
    rw [← Fintype.sum_equiv e
      (fun p => if lawBX p.1 + lawBX p.2 = a ∧ lawBY p.1 + lawBY p.2 = b
        then ((1 : ℝ) / 36) else 0)
      (fun w => if wordDisp lawB w = ![a, b] then wordProb lawB w else 0)]
    · rw [Fintype.sum_prod_type]
    · intro p
      have hiff : wordDisp lawB (e p) = ![a, b] ↔
          lawBX p.1 + lawBX p.2 = a ∧ lawBY p.1 + lawBY p.2 = b := by
        constructor
        · intro h
          have h0 := congrFun h 0
          have h1 := congrFun h 1
          simp [e, wordDisp, lawB, lawBMarks, Fin.sum_univ_two] at h0 h1
          exact ⟨h0, h1⟩
        · rintro ⟨h0, h1⟩
          ext j
          fin_cases j
          · simpa [e, wordDisp, lawB, lawBMarks, Fin.sum_univ_two] using h0
          · simpa [e, wordDisp, lawB, lawBMarks, Fin.sum_univ_two] using h1
      have hprob : wordProb lawB (e p) = 1 / 36 := by
        simp [e, wordProb, lawB, Fin.prod_univ_two]
        norm_num
      simp [hiff, hprob]
  have hmass0 : rwMass lawB 2 0 = 1 / 6 := by
    have h0eq : (0 : Fin 2 → ℤ) = ![0, 0] := by ext j; fin_cases j <;> rfl
    rw [h0eq, hrw2]
    simp [Fin.sum_univ_succ, Fin.sum_univ_zero, lawBX, lawBY]
    norm_num
  have h0in2 : (0 : Fin 2 → ℤ) ∈ reachableSet lawB 2 :=
    (rwMass_pos_iff_mem_reachableSet lawB 2 0).mp (by rw [hmass0]; norm_num)
  have hdepth : IsAliasDepth lawB 2 := by
    refine ⟨⟨0, 0, by omega, by rw [reachableSet_zero]; exact Finset.mem_singleton_self 0, h0in2⟩, ?_⟩
    intro k hk ⟨x, m, hmk, hxm, hxk⟩
    have hle1 : k ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with rfl | rfl
    · omega
    · have hm0 : m = 0 := by omega
      subst hm0
      rw [reachableSet_zero, Finset.mem_singleton] at hxm
      subst hxm
      exact zero_not_mem_reachableSet_one lawB hxk
  refine ⟨hdepth, ?_⟩
  rw [alias_coeff_order_two, hmass0]
  have hreach1 : reachableSet lawB 1 = Finset.univ.image lawBMarks := by
    ext x
    rw [mem_reachableSet_iff_exists, Finset.mem_image]
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨w 0, Finset.mem_univ _, ?_⟩
      ext j
      simp [wordDisp, lawB]
    · rintro ⟨i, _, rfl⟩
      refine ⟨fun _ => i, ?_⟩
      ext j
      simp [wordDisp, lawB]
  have hinj : Function.Injective lawBMarks := by
    intro i₁ i₂ hij
    fin_cases i₁ <;> fin_cases i₂ <;> first
      | rfl
      | (exfalso
         have h0 := congrFun hij 0
         have h1 := congrFun hij 1
         simp [lawBMarks, lawBX, lawBY] at h0 h1)
  have hmass_each : ∀ i : Fin 6, rwMass lawB 2 (lawBMarks i) = 1 / 18 := by
    intro i
    unfold lawBMarks
    rw [hrw2]
    fin_cases i <;>
    · simp [Fin.sum_univ_succ, Fin.sum_univ_zero, lawBX, lawBY]
      norm_num
  have hsum1 : ∑ x ∈ reachableSet lawB 1, rwMass lawB 2 x = 1 / 3 := by
    rw [hreach1, Finset.sum_image (fun i₁ _ i₂ _ hij => hinj hij)]
    rw [Finset.sum_congr rfl (fun i _ => hmass_each i)]
    simp
    norm_num
  rw [hsum1]
  norm_num

end SampledClock

end
