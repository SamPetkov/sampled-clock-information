import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Real.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import SampledClock.Basic

/-!
# Holding-Time Information Loss and Finite-Generator Classification

Formalization of the algebraic and formal-power-series core of Section 3
(`sec_holding.tex`) and Appendix B (`fixed_generator_details.tex`):
- Finite row-generator `FiniteGenerator n` with strictly positive stationary law `π`,
  off-diagonal matrix `B`, escape rates `a_i`, activity `ā`, path-alias coefficients
  `A_2(Q)` and `A_3(Q)`, and holding-time coefficient `H(Q)`.
- Vanishing criterion for irreducible generators: `H(Q) = 0 ↔ ∀ i j, a_i = a_j`.
- Exact formal Taylor-series classification of the missing log-clock information
  `ℳ_Q(t) = ā t - t^2 ∑_{i,j} π_i ((Q e^{tQ})_{ij})^2 / (e^{tQ})_{ij}`:
  order `t` cancels identically, order `t^2` has coefficient `A_2(Q)`, and when
  `A_2(Q) = 0` order `t^3` has coefficient `A_3(Q) + H(Q)` (algebraic core of
  Theorem 3.2 `thm:classification`).
- Remark 3.3 (`rem:birth-death`): every reversible generator with an allowed transition
  has `A_2(Q) > 0`; exact birth-death formulas for `A_2(Q)` and `H(Q)`; specialization
  to the Ehrenfest generator (`a_i = Ω`, `H = 0`, `A_2 = Ω (Ω + 1)`).
- Heterogeneous three-cycle `(1, 2, 3)` exact witness:
  `π = (6/11, 3/11, 2/11)`, `ā = 18/11`, `A_2 = 0`, `A_3 = 9`, `H = 3/11`,
  `A_3 + H = 102/11`.

Author: Samuil Petkov.
-/

noncomputable section

namespace SampledClock

open scoped Classical


/-! ### Finite row generators and loss coefficients -/

/-- A finite-state row generator `Q` on `Fin n` with a strictly positive stationary
distribution `π`. -/
structure FiniteGenerator (n : ℕ) where
  q : Fin n → Fin n → ℝ
  pi : Fin n → ℝ
  offDiag_nonneg : ∀ i j, i ≠ j → 0 ≤ q i j
  row_sum_zero : ∀ i, ∑ j : Fin n, q i j = 0
  pi_pos : ∀ i, 0 < pi i
  pi_sum : ∑ i : Fin n, pi i = 1
  stationary : ∀ j, ∑ i : Fin n, pi i * q i j = 0

/-- Off-diagonal part `B` of a generator `Q` (`B_{ii} = 0`). -/
def offDiag {n : ℕ} (G : FiniteGenerator n) (i j : Fin n) : ℝ :=
  if i = j then 0 else G.q i j

/-- Escape rate `a_i = -Q_{ii} = ∑_{j ≠ i} Q_{ij}`. -/
def escapeRate {n : ℕ} (G : FiniteGenerator n) (i : Fin n) : ℝ :=
  -G.q i i

/-- Stationary dynamical activity `ā = ∑_i π_i a_i`. -/
def activity {n : ℕ} (G : FiniteGenerator n) : ℝ :=
  ∑ i : Fin n, G.pi i * escapeRate G i

/-- Matrix product on `Fin n → Fin n → ℝ`. -/
def matMul {n : ℕ} (A B : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  ∑ k : Fin n, A i k * B k j

/-- Square `B^2` of the off-diagonal part of `Q`. -/
def offDiagSq {n : ℕ} (G : FiniteGenerator n) : Fin n → Fin n → ℝ :=
  matMul (offDiag G) (offDiag G)

/-- Cube `B^3` of the off-diagonal part of `Q`. -/
def offDiagCube {n : ℕ} (G : FiniteGenerator n) : Fin n → Fin n → ℝ :=
  matMul (offDiagSq G) (offDiag G)

/-- Square `Q^2` of the generator `Q`. -/
def genSq {n : ℕ} (G : FiniteGenerator n) : Fin n → Fin n → ℝ :=
  matMul G.q G.q

/-- Cube `Q^3` of the generator `Q`. -/
def genCube {n : ℕ} (G : FiniteGenerator n) : Fin n → Fin n → ℝ :=
  matMul (genSq G) G.q

/-- Quadratic path-alias coefficient `A_2(Q)` (Eq. `eq:A2`). -/
def coeffA2 {n : ℕ} (G : FiniteGenerator n) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin n, G.pi i *
    (4 * offDiagSq G i i +
      ∑ j : Fin n, if i ≠ j ∧ 0 < G.q i j then offDiagSq G i j else 0)

/-- Holding-time loss coefficient `H(Q)` (Eq. `eq:Hgeneral`). -/
def coeffH {n : ℕ} (G : FiniteGenerator n) : ℝ :=
  (1 / 12 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
    G.pi i * offDiag G i j * (escapeRate G i - escapeRate G j) ^ 2

/-- Shortest directed-walk length capped at `3`: `m_{ij} ∈ {0, 1, 2, 3}`. -/
def walkLenCap3 {n : ℕ} (G : FiniteGenerator n) (i j : Fin n) : ℕ :=
  if i = j then 0
  else if 0 < G.q i j then 1
  else if 0 < offDiagSq G i j then 2
  else 3

/-- Cubic path-alias coefficient `A_3(Q)` (Eq. `eq:A3`, defined when `A_2(Q) = 0`). -/
def coeffA3 {n : ℕ} (G : FiniteGenerator n) : ℝ :=
  (1 / 6 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
    if walkLenCap3 G i j < 3 then
      G.pi i * ((3 - walkLenCap3 G i j : ℕ) : ℝ) ^ 2 * offDiagCube G i j
    else 0

/-! ### Basic generator identities and nonnegativity -/

lemma offDiag_nonneg {n : ℕ} (G : FiniteGenerator n) (i j : Fin n) :
    0 ≤ offDiag G i j := by
  unfold offDiag
  split_ifs with h
  · exact le_rfl
  · exact G.offDiag_nonneg i j h

lemma q_eq_offDiag_sub_diag {n : ℕ} (G : FiniteGenerator n) (i j : Fin n) :
    G.q i j = offDiag G i j - if i = j then escapeRate G i else 0 := by
  unfold offDiag escapeRate
  by_cases h : i = j
  · subst h; simp
  · simp [h]

lemma escapeRate_eq_sum_offDiag {n : ℕ} (G : FiniteGenerator n) (i : Fin n) :
    escapeRate G i = ∑ j : Fin n, offDiag G i j := by
  have h := G.row_sum_zero i
  have hsplit : ∑ j : Fin n, G.q i j = G.q i i + ∑ j : Fin n, offDiag G i j := by
    have hterm : ∀ j : Fin n, G.q i j = (if j = i then G.q i i else 0) + offDiag G i j := by
      intro j
      unfold offDiag
      by_cases hji : j = i
      · subst hji; simp
      · have hij : i ≠ j := fun hc => hji hc.symm
        simp [hji, hij]
    rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_add_distrib]
    simp
  unfold escapeRate
  linarith

lemma escapeRate_nonneg {n : ℕ} (G : FiniteGenerator n) (i : Fin n) :
    0 ≤ escapeRate G i := by
  rw [escapeRate_eq_sum_offDiag]
  exact Finset.sum_nonneg fun j _ => offDiag_nonneg G i j

lemma stationary_offDiag {n : ℕ} (G : FiniteGenerator n) (j : Fin n) :
    ∑ i : Fin n, G.pi i * offDiag G i j = G.pi j * escapeRate G j := by
  have h := G.stationary j
  have hsplit : ∑ i : Fin n, G.pi i * G.q i j =
      G.pi j * G.q j j + ∑ i : Fin n, G.pi i * offDiag G i j := by
    have hterm : ∀ i : Fin n,
        G.pi i * G.q i j = (if i = j then G.pi j * G.q j j else 0) + G.pi i * offDiag G i j := by
      intro i
      unfold offDiag
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib]
    simp
  unfold escapeRate
  linarith

lemma offDiagSq_nonneg {n : ℕ} (G : FiniteGenerator n) (i j : Fin n) :
    0 ≤ offDiagSq G i j := by
  unfold offDiagSq matMul
  exact Finset.sum_nonneg fun k _ => mul_nonneg (offDiag_nonneg G i k) (offDiag_nonneg G k j)

lemma offDiagCube_nonneg {n : ℕ} (G : FiniteGenerator n) (i j : Fin n) :
    0 ≤ offDiagCube G i j := by
  unfold offDiagCube matMul
  exact Finset.sum_nonneg fun k _ => mul_nonneg (offDiagSq_nonneg G i k) (offDiag_nonneg G k j)

lemma coeffA2_nonneg {n : ℕ} (G : FiniteGenerator n) : 0 ≤ coeffA2 G := by
  unfold coeffA2
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg
  intro i _
  apply mul_nonneg (le_of_lt (G.pi_pos i))
  apply add_nonneg
  · exact mul_nonneg (by norm_num) (offDiagSq_nonneg G i i)
  · apply Finset.sum_nonneg
    intro j _
    split_ifs
    · exact offDiagSq_nonneg G i j
    · exact le_rfl

lemma coeffH_nonneg {n : ℕ} (G : FiniteGenerator n) : 0 ≤ coeffH G := by
  unfold coeffH
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  exact mul_nonneg (mul_nonneg (le_of_lt (G.pi_pos i)) (offDiag_nonneg G i j)) (sq_nonneg _)

lemma coeffA3_nonneg {n : ℕ} (G : FiniteGenerator n) : 0 ≤ coeffA3 G := by
  unfold coeffA3
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  split_ifs
  · exact mul_nonneg (mul_nonneg (le_of_lt (G.pi_pos i)) (sq_nonneg _)) (offDiagCube_nonneg G i j)
  · exact le_rfl

/-! ### Irreducibility and vanishing of the holding-time coefficient -/

/-- Directed reachability along positive off-diagonal transitions of `Q`. -/
def GenReachable {n : ℕ} (G : FiniteGenerator n) : Fin n → Fin n → Prop :=
  Relation.ReflTransGen (fun u v => u ≠ v ∧ 0 < G.q u v)

/-- A finite generator is irreducible if every state is reachable from every other state. -/
def IsIrreducible {n : ℕ} (G : FiniteGenerator n) : Prop :=
  ∀ i j : Fin n, GenReachable G i j

/-- For an irreducible generator, `H(Q) = 0` if and only if all escape rates are equal. -/
theorem coeffH_eq_zero_iff_const_escape {n : ℕ} (G : FiniteGenerator n)
    (hirr : IsIrreducible G) :
    coeffH G = 0 ↔ ∀ i j : Fin n, escapeRate G i = escapeRate G j := by
  constructor
  · intro hH
    have hsum0 : ∑ i : Fin n, ∑ j : Fin n,
        G.pi i * offDiag G i j * (escapeRate G i - escapeRate G j) ^ 2 = 0 := by
      unfold coeffH at hH
      linarith
    have hterm_nn : ∀ i j : Fin n,
        0 ≤ G.pi i * offDiag G i j * (escapeRate G i - escapeRate G j) ^ 2 := fun i j =>
      mul_nonneg (mul_nonneg (le_of_lt (G.pi_pos i)) (offDiag_nonneg G i j)) (sq_nonneg _)
    have houter : ∀ i : Fin n,
        ∑ j : Fin n, G.pi i * offDiag G i j * (escapeRate G i - escapeRate G j) ^ 2 = 0 := by
      intro i
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
        Finset.sum_nonneg fun j _ => hterm_nn k j)).mp hsum0 i (Finset.mem_univ i)
    have hedge : ∀ u v : Fin n, u ≠ v → 0 < G.q u v → escapeRate G u = escapeRate G v := by
      intro u v huv hquv
      have hzv : G.pi u * offDiag G u v * (escapeRate G u - escapeRate G v) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hterm_nn u j)).mp (houter u) v
          (Finset.mem_univ v)
      have hoff : offDiag G u v = G.q u v := if_neg huv
      rw [hoff] at hzv
      have hpos : 0 < G.pi u * G.q u v := mul_pos (G.pi_pos u) hquv
      have hsq : (escapeRate G u - escapeRate G v) ^ 2 = 0 := by nlinarith
      have hsub : escapeRate G u - escapeRate G v = 0 := sq_eq_zero_iff.mp hsq
      linarith
    intro i j
    have hreach := hirr i j
    induction hreach with
    | refl => rfl
    | tail _ hstep ih =>
      exact ih.trans (hedge _ _ hstep.1 hstep.2)
  · intro hconst
    unfold coeffH
    have hzero : ∑ i : Fin n, ∑ j : Fin n,
        G.pi i * offDiag G i j * (escapeRate G i - escapeRate G j) ^ 2 = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      apply Finset.sum_eq_zero
      intro j _
      rw [hconst i j, sub_self]
      ring
    rw [hzero, mul_zero]

/-! ### Formal Taylor-series classification of `ℳ_Q(t)` (algebraic core of Theorem 3.2) -/

lemma genSq_row_sum_zero {n : ℕ} (G : FiniteGenerator n) (i : Fin n) :
    ∑ j : Fin n, genSq G i j = 0 := by
  unfold genSq matMul
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k _
  rw [← Finset.mul_sum, G.row_sum_zero k, mul_zero]

lemma genCube_row_sum_zero {n : ℕ} (G : FiniteGenerator n) (i : Fin n) :
    ∑ j : Fin n, genCube G i j = 0 := by
  unfold genCube matMul
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k _
  rw [← Finset.mul_sum, G.row_sum_zero k, mul_zero]

lemma genSq_eq {n : ℕ} (G : FiniteGenerator n) (i j : Fin n) :
    genSq G i j = offDiagSq G i j - (escapeRate G i + escapeRate G j) * offDiag G i j +
      if i = j then escapeRate G i ^ 2 else 0 := by
  unfold genSq offDiagSq matMul
  have hterm : ∀ k : Fin n,
      G.q i k * G.q k j =
        offDiag G i k * offDiag G k j -
        (if i = k then escapeRate G i * offDiag G k j else 0) -
        (if k = j then offDiag G i k * escapeRate G j else 0) +
        (if i = k ∧ k = j then escapeRate G i * escapeRate G j else 0) := by
    intro k
    rw [q_eq_offDiag_sub_diag G i k, q_eq_offDiag_sub_diag G k j]
    by_cases h1 : i = k
    · subst h1
      by_cases h2 : i = j
      · subst h2; simp; ring
      · simp [h2]; ring
    · by_cases h2 : k = j
      · subst h2; simp [h1]; ring
      · simp [h1, h2]
  rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  have s1 : (∑ k : Fin n, if i = k then escapeRate G i * offDiag G k j else 0) =
      escapeRate G i * offDiag G i j := by
    simp
  have s2 : (∑ k : Fin n, if k = j then offDiag G i k * escapeRate G j else 0) =
      offDiag G i j * escapeRate G j := by
    simp
  have s3 : (∑ k : Fin n, if i = k ∧ k = j then escapeRate G i * escapeRate G j else 0) =
      if i = j then escapeRate G i ^ 2 else 0 := by
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      have hsimpl : ∀ k : Fin n,
          (if i = k ∧ k = i then escapeRate G i * escapeRate G i else 0) =
            if k = i then escapeRate G i ^ 2 else 0 := by
        intro k
        by_cases hki : k = i
        · subst hki; simp [sq]
        · have hik : i ≠ k := fun h => hki h.symm
          simp [hki, hik]
      rw [Finset.sum_congr rfl (fun k _ => hsimpl k)]
      simp
    · rw [if_neg hij]
      apply Finset.sum_eq_zero
      intro k _
      rw [if_neg]
      rintro ⟨rfl, rfl⟩
      exact hij rfl
  rw [s1, s2, s3]
  ring

/-- Formal order-1 coefficient of `t^2 ((Q e^{tQ})_{ij})^2 / (e^{tQ})_{ij}`. -/
def endpointCoeff1 {n : ℕ} (G : FiniteGenerator n) (i j : Fin n) : ℝ :=
  if i ≠ j ∧ 0 < G.q i j then G.q i j else 0

/-- Formal order-2 coefficient of `t^2 ((Q e^{tQ})_{ij})^2 / (e^{tQ})_{ij}`. -/
def endpointCoeff2 {n : ℕ} (G : FiniteGenerator n) (i j : Fin n) : ℝ :=
  if i = j then G.q i i ^ 2
  else if 0 < G.q i j then (3 / 2 : ℝ) * genSq G i j
  else 2 * offDiagSq G i j

/-- Formal order-3 coefficient of `t^2 ((Q e^{tQ})_{ij})^2 / (e^{tQ})_{ij}` when `A_2(Q) = 0`. -/
def endpointCoeff3 {n : ℕ} (G : FiniteGenerator n) (i j : Fin n) : ℝ :=
  if i = j then 2 * G.q i i * genSq G i i - G.q i i ^ 3
  else if 0 < G.q i j then (5 / 6 : ℝ) * genCube G i j + (genSq G i j) ^ 2 / (4 * G.q i j)
  else if 0 < offDiagSq G i j then (4 / 3 : ℝ) * genCube G i j
  else (3 / 2 : ℝ) * offDiagCube G i j

/-- Order `t` identity: the linear endpoint information coefficient equals the full
dynamical activity `ā`, so the `O(t)` missing-information coefficient is identically `0`. -/
theorem formal_missing_order_one {n : ℕ} (G : FiniteGenerator n) :
    activity G - ∑ i : Fin n, ∑ j : Fin n, G.pi i * endpointCoeff1 G i j = 0 := by
  have hinner : ∀ i : Fin n, ∑ j : Fin n, endpointCoeff1 G i j = escapeRate G i := by
    intro i
    rw [escapeRate_eq_sum_offDiag]
    apply Finset.sum_congr rfl
    intro j _
    unfold endpointCoeff1 offDiag
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg hij]
      by_cases hpos : 0 < G.q i j
      · rw [if_pos ⟨hij, hpos⟩]
      · rw [if_neg (fun hc => hpos hc.2)]
        have hnn := G.offDiag_nonneg i j hij
        linarith
  have hsum : ∑ i : Fin n, ∑ j : Fin n, G.pi i * endpointCoeff1 G i j = activity G := by
    unfold activity
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.mul_sum, hinner i]
  linarith

/-- Order `t^2` identity (algebraic core of Theorem 3.2, Eq. `eq:Mtwo`):
the formal `t^2` coefficient of `ℳ_Q(t)` equals `A_2(Q)`. -/
theorem formal_missing_order_two {n : ℕ} (G : FiniteGenerator n) :
    -(∑ i : Fin n, ∑ j : Fin n, G.pi i * endpointCoeff2 G i j) = coeffA2 G := by
  -- For each i, eliminate the m_ij ≥ 2 offDiagSq sum using ∑_j (Q^2)_{ij} = 0
  have hrow : ∀ i : Fin n,
      (∑ j : Fin n, endpointCoeff2 G i j) =
        -(2 * offDiagSq G i i +
            (1 / 2 : ℝ) * ∑ j : Fin n, if i ≠ j ∧ 0 < G.q i j then offDiagSq G i j else 0) +
        (1 / 2 : ℝ) * (∑ j : Fin n, offDiag G i j * escapeRate G j - escapeRate G i ^ 2) := by
    intro i
    have hdiff : ∀ j : Fin n,
        endpointCoeff2 G i j - 2 * genSq G i j =
          if i = j then G.q i i ^ 2 - 2 * genSq G i i
          else if 0 < G.q i j then -(1 / 2 : ℝ) * genSq G i j
          else 0 := by
      intro j
      unfold endpointCoeff2
      by_cases hij : i = j
      · subst hij; simp
      · rw [if_neg hij, if_neg hij]
        by_cases hpos : 0 < G.q i j
        · rw [if_pos hpos, if_pos hpos]; ring
        · rw [if_neg hpos, if_neg hpos]
          have hq0 : G.q i j = 0 := by
            have := G.offDiag_nonneg i j hij
            linarith
          have hoff0 : offDiag G i j = 0 := by unfold offDiag; rw [if_neg hij, hq0]
          rw [genSq_eq G i j, if_neg hij, hoff0]
          ring
    have hsum_sub : (∑ j : Fin n, endpointCoeff2 G i j) =
        ∑ j : Fin n, (endpointCoeff2 G i j - 2 * genSq G i j) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, genSq_row_sum_zero G i, mul_zero, sub_zero]
    rw [hsum_sub, Finset.sum_congr rfl (fun j _ => hdiff j)]
    -- Separate j = i and j ≠ i with q_{ij} > 0
    have hsplit : ∀ j : Fin n,
        (if i = j then G.q i i ^ 2 - 2 * genSq G i i
         else if 0 < G.q i j then -(1 / 2 : ℝ) * genSq G i j else 0) =
        (if j = i then -2 * offDiagSq G i i - escapeRate G i ^ 2 else 0) +
        (-(1 / 2 : ℝ) * (if i ≠ j ∧ 0 < G.q i j then offDiagSq G i j else 0)) +
        ((1 / 2 : ℝ) * (escapeRate G i + escapeRate G j) * offDiag G i j) := by
      intro j
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, if_pos rfl, if_neg (fun hc => hc.1 rfl)]
        rw [genSq_eq G i i, if_pos rfl]
        unfold offDiag escapeRate
        simp
        ring
      · have hji : j ≠ i := fun h => hij h.symm
        rw [if_neg hij, if_neg hji]
        by_cases hpos : 0 < G.q i j
        · rw [if_pos hpos, if_pos ⟨hij, hpos⟩, genSq_eq G i j, if_neg hij]
          ring
        · rw [if_neg hpos, if_neg (fun hc => hpos hc.2)]
          have hq0 : G.q i j = 0 := by have := G.offDiag_nonneg i j hij; linarith
          have hoff0 : offDiag G i j = 0 := by unfold offDiag; rw [if_neg hij, hq0]
          rw [hoff0]
          ring
    rw [Finset.sum_congr rfl (fun j _ => hsplit j), Finset.sum_add_distrib,
      Finset.sum_add_distrib]
    have hterm1 : (∑ j : Fin n, if j = i then -2 * offDiagSq G i i - escapeRate G i ^ 2 else 0) =
        -2 * offDiagSq G i i - escapeRate G i ^ 2 := by simp
    have hterm2 : (∑ j : Fin n,
        -(1 / 2 : ℝ) * (if i ≠ j ∧ 0 < G.q i j then offDiagSq G i j else 0)) =
        -(1 / 2 : ℝ) * ∑ j : Fin n, if i ≠ j ∧ 0 < G.q i j then offDiagSq G i j else 0 := by
      rw [← Finset.mul_sum]
    have hterm3 : (∑ j : Fin n, (1 / 2 : ℝ) * (escapeRate G i + escapeRate G j) * offDiag G i j) =
        (1 / 2 : ℝ) * escapeRate G i ^ 2 +
          (1 / 2 : ℝ) * ∑ j : Fin n, offDiag G i j * escapeRate G j := by
      have hexp : ∀ j : Fin n,
          (1 / 2 : ℝ) * (escapeRate G i + escapeRate G j) * offDiag G i j =
            ((1 / 2 : ℝ) * escapeRate G i) * offDiag G i j +
            (1 / 2 : ℝ) * (offDiag G i j * escapeRate G j) := by
        intro j; ring
      rw [Finset.sum_congr rfl (fun j _ => hexp j), Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← escapeRate_eq_sum_offDiag G i]
      ring
    rw [hterm1, hterm2, hterm3]
    ring
  -- Weight by π_i and sum over i; stationarity cancels the escape-rate term
  have hstat_cancel :
      ∑ i : Fin n, G.pi i *
        (∑ j : Fin n, offDiag G i j * escapeRate G j - escapeRate G i ^ 2) = 0 := by
    have h1 : (∑ i : Fin n, G.pi i *
        (∑ j : Fin n, offDiag G i j * escapeRate G j - escapeRate G i ^ 2)) =
        (∑ i : Fin n, ∑ j : Fin n, G.pi i * offDiag G i j * escapeRate G j) -
        ∑ i : Fin n, G.pi i * escapeRate G i ^ 2 := by
      have hexp : ∀ i : Fin n,
          G.pi i * (∑ j : Fin n, offDiag G i j * escapeRate G j - escapeRate G i ^ 2) =
            (∑ j : Fin n, G.pi i * offDiag G i j * escapeRate G j) -
            G.pi i * escapeRate G i ^ 2 := by
        intro i
        rw [mul_sub, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro j _; ring
      rw [Finset.sum_congr rfl (fun i _ => hexp i), Finset.sum_sub_distrib]
    rw [h1, Finset.sum_comm]
    have h2 : (∑ j : Fin n, ∑ i : Fin n, G.pi i * offDiag G i j * escapeRate G j) =
        ∑ j : Fin n, G.pi j * escapeRate G j ^ 2 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_mul, stationary_offDiag G j]
      ring
    rw [h2, sub_self]
  have htotal : (∑ i : Fin n, ∑ j : Fin n, G.pi i * endpointCoeff2 G i j) =
      -coeffA2 G := by
    have hpull : ∀ i : Fin n,
        ∑ j : Fin n, G.pi i * endpointCoeff2 G i j =
          G.pi i * ∑ j : Fin n, endpointCoeff2 G i j := fun i => (Finset.mul_sum _ _ _).symm
    rw [Finset.sum_congr rfl (fun i _ => hpull i)]
    rw [Finset.sum_congr rfl (fun i _ => by rw [hrow i])]
    have hsplit : ∀ i : Fin n,
        G.pi i * (-(2 * offDiagSq G i i +
            (1 / 2 : ℝ) * ∑ j : Fin n, if i ≠ j ∧ 0 < G.q i j then offDiagSq G i j else 0) +
          (1 / 2 : ℝ) * (∑ j : Fin n, offDiag G i j * escapeRate G j - escapeRate G i ^ 2)) =
        -(1 / 2 : ℝ) * (G.pi i * (4 * offDiagSq G i i +
            ∑ j : Fin n, if i ≠ j ∧ 0 < G.q i j then offDiagSq G i j else 0)) +
        (1 / 2 : ℝ) * (G.pi i * (∑ j : Fin n, offDiag G i j * escapeRate G j -
            escapeRate G i ^ 2)) := by
      intro i; ring
    rw [Finset.sum_congr rfl (fun i _ => hsplit i), Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hstat_cancel, mul_zero, add_zero]
    unfold coeffA2
    ring
  linarith

/-- Consequence of `A_2(Q) = 0`: every two-step return `(B^2)_{ii}` and every two-step
shortcut `(B^2)_{ij}` along an edge `Q_{ij} > 0` vanishes. -/
lemma coeffA2_eq_zero_iff_no_two_cycle_or_shortcut {n : ℕ} (G : FiniteGenerator n) :
    coeffA2 G = 0 ↔
      (∀ i : Fin n, offDiagSq G i i = 0) ∧
      (∀ i j : Fin n, i ≠ j → 0 < G.q i j → offDiagSq G i j = 0) := by
  constructor
  · intro hA2
    have hsum0 : ∑ i : Fin n, G.pi i *
        (4 * offDiagSq G i i +
          ∑ j : Fin n, if i ≠ j ∧ 0 < G.q i j then offDiagSq G i j else 0) = 0 := by
      unfold coeffA2 at hA2; linarith
    have hnn : ∀ i : Fin n, 0 ≤ G.pi i *
        (4 * offDiagSq G i i +
          ∑ j : Fin n, if i ≠ j ∧ 0 < G.q i j then offDiagSq G i j else 0) := by
      intro i
      apply mul_nonneg (le_of_lt (G.pi_pos i))
      apply add_nonneg (mul_nonneg (by norm_num) (offDiagSq_nonneg G i i))
      exact Finset.sum_nonneg fun j _ => by split_ifs; exact offDiagSq_nonneg G i j; exact le_rfl
    have heach : ∀ i : Fin n,
        4 * offDiagSq G i i +
          (∑ j : Fin n, if i ≠ j ∧ 0 < G.q i j then offDiagSq G i j else 0) = 0 := by
      intro i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hnn k)).mp hsum0 i (Finset.mem_univ i)
      have hpi := G.pi_pos i
      nlinarith
    constructor
    · intro i
      have hi := heach i
      have h1 := offDiagSq_nonneg G i i
      have h2 : 0 ≤ ∑ j : Fin n, if i ≠ j ∧ 0 < G.q i j then offDiagSq G i j else 0 :=
        Finset.sum_nonneg fun j _ => by split_ifs; exact offDiagSq_nonneg G i j; exact le_rfl
      linarith
    · intro i j hij hq
      have hi := heach i
      have h1 := offDiagSq_nonneg G i i
      have hsumj : (∑ k : Fin n, if i ≠ k ∧ 0 < G.q i k then offDiagSq G i k else 0) = 0 := by
        have h2 : 0 ≤ ∑ k : Fin n, if i ≠ k ∧ 0 < G.q i k then offDiagSq G i k else 0 :=
          Finset.sum_nonneg fun k _ => by split_ifs; exact offDiagSq_nonneg G i k; exact le_rfl
        linarith
      have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => by
        split_ifs; exact offDiagSq_nonneg G i k; exact le_rfl)).mp hsumj j (Finset.mem_univ j)
      rw [if_pos ⟨hij, hq⟩] at hj
      exact hj
  · rintro ⟨hdiag, hshort⟩
    unfold coeffA2
    have hzero : ∑ i : Fin n, G.pi i *
        (4 * offDiagSq G i i +
          ∑ j : Fin n, if i ≠ j ∧ 0 < G.q i j then offDiagSq G i j else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [hdiag i]
      have hs : ∑ j : Fin n, (if i ≠ j ∧ 0 < G.q i j then offDiagSq G i j else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        split_ifs with h
        · exact hshort i j h.1 h.2
        · rfl
      rw [hs]
      ring
    rw [hzero, mul_zero]

/-- Expansion of `(Q^3)_{ij}` in terms of `B` and `a`. -/
lemma genCube_eq {n : ℕ} (G : FiniteGenerator n) (i j : Fin n) :
    genCube G i j =
      offDiagCube G i j -
      (escapeRate G i + escapeRate G j) * offDiagSq G i j -
      (∑ k : Fin n, offDiag G i k * escapeRate G k * offDiag G k j) +
      (escapeRate G i ^ 2 + escapeRate G i * escapeRate G j + escapeRate G j ^ 2) *
        offDiag G i j -
      (if i = j then escapeRate G i ^ 3 else 0) := by
  unfold genCube offDiagCube matMul
  have hterm : ∀ k : Fin n,
      genSq G i k * G.q k j =
        offDiagSq G i k * offDiag G k j -
        (if k = j then offDiagSq G i k * escapeRate G j else 0) -
        (escapeRate G i * (offDiag G i k * offDiag G k j) +
          offDiag G i k * escapeRate G k * offDiag G k j) +
        (if k = j then (escapeRate G i + escapeRate G j) * offDiag G i k * escapeRate G j else 0) +
        (if i = k then escapeRate G i ^ 2 * offDiag G k j else 0) -
        (if i = k ∧ k = j then escapeRate G i ^ 2 * escapeRate G j else 0) := by
    intro k
    rw [genSq_eq G i k, q_eq_offDiag_sub_diag G k j]
    by_cases h1 : i = k
    · subst h1
      by_cases h2 : i = j
      · subst h2; simp; ring
      · simp [h2]; ring
    · by_cases h2 : k = j
      · subst h2; simp [h1]; ring
      · simp [h1, h2]; ring
  rw [Finset.sum_congr rfl (fun k _ => hterm k)]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have s1 : (∑ k : Fin n, if k = j then offDiagSq G i k * escapeRate G j else 0) =
      offDiagSq G i j * escapeRate G j := by simp
  have s2 : (∑ k : Fin n, escapeRate G i * (offDiag G i k * offDiag G k j)) =
      escapeRate G i * offDiagSq G i j := by
    rw [← Finset.mul_sum]; rfl
  have s3 : (∑ k : Fin n, if k = j then (escapeRate G i + escapeRate G j) * offDiag G i k *
      escapeRate G j else 0) =
      (escapeRate G i + escapeRate G j) * offDiag G i j * escapeRate G j := by simp
  have s4 : (∑ k : Fin n, if i = k then escapeRate G i ^ 2 * offDiag G k j else 0) =
      escapeRate G i ^ 2 * offDiag G i j := by simp
  have s5 : (∑ k : Fin n, if i = k ∧ k = j then escapeRate G i ^ 2 * escapeRate G j else 0) =
      if i = j then escapeRate G i ^ 3 else 0 := by
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      have hsimpl : ∀ k : Fin n,
          (if i = k ∧ k = i then escapeRate G i ^ 2 * escapeRate G i else 0) =
            if k = i then escapeRate G i ^ 3 else 0 := by
        intro k
        by_cases hki : k = i
        · subst hki; simp [pow_succ]
        · have hik : i ≠ k := fun h => hki h.symm
          simp [hki, hik]
      rw [Finset.sum_congr rfl (fun k _ => hsimpl k)]
      simp
    · rw [if_neg hij]
      apply Finset.sum_eq_zero
      intro k _
      rw [if_neg]
      rintro ⟨rfl, rfl⟩
      exact hij rfl
  rw [s1, s2, s3, s4, s5]
  ring

/-- Helper: if `(B^2)_{ij} = 0`, then `∑_k B_{ik} a_k B_{kj} = 0`. -/
private lemma sum_offDiag_mul_escape_eq_zero {n : ℕ} (G : FiniteGenerator n) {i j : Fin n}
    (hB2 : offDiagSq G i j = 0) :
    ∑ k : Fin n, offDiag G i k * escapeRate G k * offDiag G k j = 0 := by
  unfold offDiagSq matMul at hB2
  have hprod0 : ∀ k : Fin n, offDiag G i k * offDiag G k j = 0 := fun k =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun l _ =>
      mul_nonneg (offDiag_nonneg G i l) (offDiag_nonneg G l j))).mp hB2 k (Finset.mem_univ k)
  apply Finset.sum_eq_zero
  intro k _
  have := hprod0 k
  calc offDiag G i k * escapeRate G k * offDiag G k j
      = (offDiag G i k * offDiag G k j) * escapeRate G k := by ring
    _ = 0 * escapeRate G k := by rw [this]
    _ = 0 := zero_mul _

/-- Order `t^3` identity (algebraic core of Theorem 3.2, Eq. `eq:Mthree`):
when `A_2(Q) = 0`, the formal `t^3` coefficient of `ℳ_Q(t)` equals `A_3(Q) + H(Q)`. -/
theorem formal_missing_order_three {n : ℕ} (G : FiniteGenerator n)
    (hA2 : coeffA2 G = 0) :
    -(∑ i : Fin n, ∑ j : Fin n, G.pi i * endpointCoeff3 G i j) =
      coeffA3 G + coeffH G := by
  obtain ⟨hdiag, hshort⟩ := (coeffA2_eq_zero_iff_no_two_cycle_or_shortcut G).mp hA2
  -- Step 1: Eliminate the m_{ij} ≥ 3 term via ∑_j (Q^3)_{ij} = 0
  have hrow_diff : ∀ i j : Fin n,
      endpointCoeff3 G i j - (3 / 2 : ℝ) * genCube G i j =
        (if i = j then
          -(9 / 6 : ℝ) * offDiagCube G i i + (1 / 2 : ℝ) * escapeRate G i ^ 3
        else if 0 < G.q i j then
          -(4 / 6 : ℝ) * offDiagCube G i j -
          (5 / 12 : ℝ) * (escapeRate G i ^ 2 + escapeRate G j ^ 2) * offDiag G i j -
          (1 / 6 : ℝ) * escapeRate G i * escapeRate G j * offDiag G i j
        else if 0 < offDiagSq G i j then
          -(1 / 6 : ℝ) * offDiagCube G i j +
          (1 / 6 : ℝ) * (escapeRate G i + escapeRate G j) * offDiagSq G i j +
          (1 / 6 : ℝ) * (∑ k : Fin n, offDiag G i k * escapeRate G k * offDiag G k j)
        else 0) := by
    intro i j
    unfold endpointCoeff3
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, if_pos rfl]
      have hB2 := hdiag i
      have hmid := sum_offDiag_mul_escape_eq_zero G hB2
      have hQ2 : genSq G i i = escapeRate G i ^ 2 := by
        rw [genSq_eq G i i, if_pos rfl, hB2]
        unfold offDiag; simp
      have hQ3 : genCube G i i = offDiagCube G i i - escapeRate G i ^ 3 := by
        rw [genCube_eq G i i, if_pos rfl, hB2, hmid]
        unfold offDiag; simp
      rw [hQ2, hQ3]
      unfold escapeRate
      ring
    · rw [if_neg hij, if_neg hij]
      by_cases hq : 0 < G.q i j
      · rw [if_pos hq, if_pos hq]
        have hB2 := hshort i j hij hq
        have hmid := sum_offDiag_mul_escape_eq_zero G hB2
        have hoff : offDiag G i j = G.q i j := if_neg hij
        have hQ2 : genSq G i j = -(escapeRate G i + escapeRate G j) * G.q i j := by
          rw [genSq_eq G i j, if_neg hij, hB2, hoff]; ring
        have hQ3 : genCube G i j = offDiagCube G i j +
            (escapeRate G i ^ 2 + escapeRate G i * escapeRate G j + escapeRate G j ^ 2) *
              G.q i j := by
          rw [genCube_eq G i j, if_neg hij, hB2, hmid, hoff]; ring
        rw [hQ2, hQ3, hoff]
        have hq0 : G.q i j ≠ 0 := ne_of_gt hq
        field_simp
        ring
      · rw [if_neg hq, if_neg hq]
        have hq0 : G.q i j = 0 := by have := G.offDiag_nonneg i j hij; linarith
        have hoff0 : offDiag G i j = 0 := by unfold offDiag; rw [if_neg hij, hq0]
        by_cases hB2pos : 0 < offDiagSq G i j
        · rw [if_pos hB2pos, if_pos hB2pos]
          rw [genCube_eq G i j, if_neg hij, hoff0]
          ring
        · rw [if_neg hB2pos, if_neg hB2pos]
          have hB20 : offDiagSq G i j = 0 := by have := offDiagSq_nonneg G i j; linarith
          have hmid := sum_offDiag_mul_escape_eq_zero G hB20
          rw [genCube_eq G i j, if_neg hij, hoff0, hB20, hmid]
          ring
  -- Step 2: Notice that the m = 2 escape-rate terms actually vanish whenever m ≠ 2!
  have hB2_vanish_else : ∀ i j : Fin n,
      (if i = j then (0 : ℝ) else if 0 < G.q i j then 0 else if 0 < offDiagSq G i j then
        (1 / 6 : ℝ) * (escapeRate G i + escapeRate G j) * offDiagSq G i j +
        (1 / 6 : ℝ) * (∑ k : Fin n, offDiag G i k * escapeRate G k * offDiag G k j)
      else 0) =
      (1 / 6 : ℝ) * (escapeRate G i + escapeRate G j) * offDiagSq G i j +
      (1 / 6 : ℝ) * (∑ k : Fin n, offDiag G i k * escapeRate G k * offDiag G k j) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, hdiag i, sum_offDiag_mul_escape_eq_zero G (hdiag i)]
      ring
    · rw [if_neg hij]
      by_cases hq : 0 < G.q i j
      · rw [if_pos hq, hshort i j hij hq, sum_offDiag_mul_escape_eq_zero G (hshort i j hij hq)]
        ring
      · rw [if_neg hq]
        by_cases hB2pos : 0 < offDiagSq G i j
        · rw [if_pos hB2pos]
        · rw [if_neg hB2pos]
          have hB20 : offDiagSq G i j = 0 := by have := offDiagSq_nonneg G i j; linarith
          rw [hB20, sum_offDiag_mul_escape_eq_zero G hB20]
          ring
  -- Step 3: Split each (i, j) term into its B^3 part (= -A_3 term) + its escape-rate part
  have hdecomp : ∀ i j : Fin n,
      endpointCoeff3 G i j - (3 / 2 : ℝ) * genCube G i j =
        -(1 / 6 : ℝ) * (if walkLenCap3 G i j < 3 then
            ((3 - walkLenCap3 G i j : ℕ) : ℝ) ^ 2 * offDiagCube G i j else 0) +
        (if i = j then (1 / 2 : ℝ) * escapeRate G i ^ 3 else 0) +
        (-(5 / 12 : ℝ) * (escapeRate G i ^ 2 + escapeRate G j ^ 2) * offDiag G i j -
          (1 / 6 : ℝ) * escapeRate G i * escapeRate G j * offDiag G i j) +
        ((1 / 6 : ℝ) * (escapeRate G i + escapeRate G j) * offDiagSq G i j +
          (1 / 6 : ℝ) * (∑ k : Fin n, offDiag G i k * escapeRate G k * offDiag G k j)) := by
    intro i j
    rw [hrow_diff i j, ← hB2_vanish_else i j]
    unfold walkLenCap3
    by_cases hij : i = j
    · subst hij
      have hoff0 : offDiag G i i = 0 := if_pos rfl
      simp [hoff0]
      ring
    · rw [if_neg hij, if_neg hij, if_neg hij, if_neg hij]
      by_cases hq : 0 < G.q i j
      · simp [hq]
        ring
      · have hq0 : G.q i j = 0 := by have := G.offDiag_nonneg i j hij; linarith
        have hoff0 : offDiag G i j = 0 := by unfold offDiag; rw [if_neg hij, hq0]
        by_cases hB2pos : 0 < offDiagSq G i j
        · simp [hq, hB2pos, hoff0]
          ring
        · simp [hq, hB2pos, hoff0]
  -- Step 4: Sum weighted by π_i
  have hsum_eq : (∑ i : Fin n, ∑ j : Fin n, G.pi i * endpointCoeff3 G i j) =
      ∑ i : Fin n, ∑ j : Fin n, G.pi i * (endpointCoeff3 G i j - (3 / 2 : ℝ) * genCube G i j) := by
    apply Finset.sum_congr rfl
    intro i _
    have hmul : ∀ j : Fin n,
        G.pi i * (endpointCoeff3 G i j - (3 / 2 : ℝ) * genCube G i j) =
          G.pi i * endpointCoeff3 G i j - (G.pi i * (3 / 2 : ℝ)) * genCube G i j := by
      intro j; ring
    rw [Finset.sum_congr rfl (fun j _ => hmul j), Finset.sum_sub_distrib]
    have h0 : ∑ j : Fin n, G.pi i * (3 / 2 : ℝ) * genCube G i j = 0 := by
      rw [← Finset.mul_sum, genCube_row_sum_zero G i, mul_zero]
    rw [h0, sub_zero]
  -- Compute the three stationary escape-rate sums
  set S3 : ℝ := ∑ i : Fin n, G.pi i * escapeRate G i ^ 3
  set S12 : ℝ := ∑ i : Fin n, ∑ j : Fin n, G.pi i * offDiag G i j * escapeRate G i * escapeRate G j
  have hSum_a2B : (∑ i : Fin n, ∑ j : Fin n, G.pi i * (escapeRate G i ^ 2 * offDiag G i j)) = S3 := by
    apply Finset.sum_congr rfl
    intro i _
    have h1 : ∀ j : Fin n, G.pi i * (escapeRate G i ^ 2 * offDiag G i j) =
        (G.pi i * escapeRate G i ^ 2) * offDiag G i j := fun j => by ring
    rw [Finset.sum_congr rfl (fun j _ => h1 j), ← Finset.mul_sum, ← escapeRate_eq_sum_offDiag G i]
    ring
  have hSum_b2B : (∑ i : Fin n, ∑ j : Fin n, G.pi i * (escapeRate G j ^ 2 * offDiag G i j)) = S3 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    have h1 : ∀ i : Fin n, G.pi i * (escapeRate G j ^ 2 * offDiag G i j) =
        (G.pi i * offDiag G i j) * escapeRate G j ^ 2 := fun i => by ring
    rw [Finset.sum_congr rfl (fun i _ => h1 i), ← Finset.sum_mul, stationary_offDiag G j]
    ring
  have hSum_aB2 : (∑ i : Fin n, ∑ j : Fin n, G.pi i * (escapeRate G i * offDiagSq G i j)) = S12 := by
    unfold offDiagSq matMul
    have h1 : ∀ i : Fin n,
        ∑ j : Fin n, G.pi i * (escapeRate G i * ∑ k : Fin n, offDiag G i k * offDiag G k j) =
        ∑ k : Fin n, G.pi i * offDiag G i k * escapeRate G i * escapeRate G k := by
      intro i
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      have h2 : ∀ j : Fin n,
          G.pi i * (escapeRate G i * (offDiag G i k * offDiag G k j)) =
            (G.pi i * offDiag G i k * escapeRate G i) * offDiag G k j := fun j => by ring
      rw [Finset.sum_congr rfl (fun j _ => h2 j), ← Finset.mul_sum,
        ← escapeRate_eq_sum_offDiag G k]
    exact Finset.sum_congr rfl (fun i _ => h1 i)
  have hSum_bB2 : (∑ i : Fin n, ∑ j : Fin n, G.pi i * (escapeRate G j * offDiagSq G i j)) = S12 := by
    unfold offDiagSq matMul
    have h1 : (∑ i : Fin n, ∑ j : Fin n,
        G.pi i * (escapeRate G j * ∑ k : Fin n, offDiag G i k * offDiag G k j)) =
        ∑ k : Fin n, ∑ j : Fin n,
          (∑ i : Fin n, G.pi i * offDiag G i k) * offDiag G k j * escapeRate G j := by
      have hstep : ∀ i : Fin n,
          (∑ j : Fin n, G.pi i * (escapeRate G j * ∑ k : Fin n, offDiag G i k * offDiag G k j)) =
          ∑ k : Fin n, ∑ j : Fin n, G.pi i * offDiag G i k * offDiag G k j * escapeRate G j := by
        intro i
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro k _
        apply Finset.sum_congr rfl; intro j _; ring
      rw [Finset.sum_congr rfl (fun i _ => hstep i), Finset.sum_comm]
      apply Finset.sum_congr rfl; intro k _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      rw [← Finset.sum_mul, ← Finset.sum_mul]
    rw [h1]
    apply Finset.sum_congr rfl; intro k _
    apply Finset.sum_congr rfl; intro j _
    rw [stationary_offDiag G k]
    ring
  have hSum_BaB : (∑ i : Fin n, ∑ j : Fin n,
      G.pi i * ∑ k : Fin n, offDiag G i k * escapeRate G k * offDiag G k j) = S3 := by
    have h1 : ∀ i : Fin n,
        (∑ j : Fin n, G.pi i * ∑ k : Fin n, offDiag G i k * escapeRate G k * offDiag G k j) =
        ∑ k : Fin n, G.pi i * offDiag G i k * escapeRate G k ^ 2 := by
      intro i
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro k _
      have h2 : ∀ j : Fin n,
          G.pi i * (offDiag G i k * escapeRate G k * offDiag G k j) =
            (G.pi i * offDiag G i k * escapeRate G k) * offDiag G k j := fun j => by ring
      rw [Finset.sum_congr rfl (fun j _ => h2 j), ← Finset.mul_sum,
        ← escapeRate_eq_sum_offDiag G k]
      ring
    rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k _
    rw [← Finset.sum_mul, stationary_offDiag G k]
    ring
  have hpull2 : ∀ (c : ℝ) (f : Fin n → Fin n → ℝ),
      (∑ i : Fin n, ∑ j : Fin n, c * f i j) = c * ∑ i : Fin n, ∑ j : Fin n, f i j := by
    intro c f
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum]
  -- Also express coeffH in terms of S3 and S12
  have hH_eq : coeffH G = (1 / 6 : ℝ) * (S3 - S12) := by
    unfold coeffH
    have hexp : ∀ i j : Fin n,
        G.pi i * offDiag G i j * (escapeRate G i - escapeRate G j) ^ 2 =
          G.pi i * (escapeRate G i ^ 2 * offDiag G i j) +
          G.pi i * (escapeRate G j ^ 2 * offDiag G i j) -
          2 * (G.pi i * offDiag G i j * escapeRate G i * escapeRate G j) := by
      intro i j; ring
    have hsum : (∑ i : Fin n, ∑ j : Fin n,
        G.pi i * offDiag G i j * (escapeRate G i - escapeRate G j) ^ 2) =
        2 * S3 - 2 * S12 := by
      rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hexp i j))]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [hpull2, hSum_a2B, hSum_b2B]
      change S3 + S3 - 2 * S12 = 2 * S3 - 2 * S12
      ring
    rw [hsum]
    ring
  -- Assemble the full sum
  have hA3_term : (∑ i : Fin n, ∑ j : Fin n,
      G.pi i * (-(1 / 6 : ℝ) * (if walkLenCap3 G i j < 3 then
          ((3 - walkLenCap3 G i j : ℕ) : ℝ) ^ 2 * offDiagCube G i j else 0))) =
      -coeffA3 G := by
    unfold coeffA3
    have h1 : ∀ i j : Fin n,
        G.pi i * (-(1 / 6 : ℝ) * (if walkLenCap3 G i j < 3 then
            ((3 - walkLenCap3 G i j : ℕ) : ℝ) ^ 2 * offDiagCube G i j else 0)) =
          -(1 / 6 : ℝ) * (if walkLenCap3 G i j < 3 then
            G.pi i * ((3 - walkLenCap3 G i j : ℕ) : ℝ) ^ 2 * offDiagCube G i j else 0) := by
      intro i j; split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => h1 i j))]
    simp only [← Finset.mul_sum]
    ring
  have hdiag_term : (∑ i : Fin n, ∑ j : Fin n,
      G.pi i * (if i = j then (1 / 2 : ℝ) * escapeRate G i ^ 3 else 0)) =
      (1 / 2 : ℝ) * S3 := by
    have h1 : ∀ i : Fin n,
        (∑ j : Fin n, G.pi i * (if i = j then (1 / 2 : ℝ) * escapeRate G i ^ 3 else 0)) =
          (1 / 2 : ℝ) * (G.pi i * escapeRate G i ^ 3) := by
      intro i
      have h2 : ∀ j : Fin n,
          G.pi i * (if i = j then (1 / 2 : ℝ) * escapeRate G i ^ 3 else 0) =
            if j = i then (1 / 2 : ℝ) * (G.pi i * escapeRate G i ^ 3) else 0 := by
        intro j
        by_cases hij : i = j
        · subst hij; simp; ring
        · have hji : j ≠ i := fun h => hij h.symm
          simp [hij, hji]
      rw [Finset.sum_congr rfl (fun j _ => h2 j)]
      simp
    rw [Finset.sum_congr rfl (fun i _ => h1 i), ← Finset.mul_sum]
  have hm1_term : (∑ i : Fin n, ∑ j : Fin n,
      G.pi i * (-(5 / 12 : ℝ) * (escapeRate G i ^ 2 + escapeRate G j ^ 2) * offDiag G i j -
        (1 / 6 : ℝ) * escapeRate G i * escapeRate G j * offDiag G i j)) =
      -(5 / 6 : ℝ) * S3 - (1 / 6 : ℝ) * S12 := by
    have hexp : ∀ i j : Fin n,
        G.pi i * (-(5 / 12 : ℝ) * (escapeRate G i ^ 2 + escapeRate G j ^ 2) * offDiag G i j -
          (1 / 6 : ℝ) * escapeRate G i * escapeRate G j * offDiag G i j) =
        -(5 / 12 : ℝ) * (G.pi i * (escapeRate G i ^ 2 * offDiag G i j)) -
        (5 / 12 : ℝ) * (G.pi i * (escapeRate G j ^ 2 * offDiag G i j)) -
        (1 / 6 : ℝ) * (G.pi i * offDiag G i j * escapeRate G i * escapeRate G j) := by
      intro i j; ring
    rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hexp i j))]
    simp only [Finset.sum_sub_distrib]
    rw [hpull2, hpull2, hpull2, hSum_a2B, hSum_b2B]
    change -(5 / 12 : ℝ) * S3 - (5 / 12 : ℝ) * S3 - (1 / 6 : ℝ) * S12 =
      -(5 / 6 : ℝ) * S3 - (1 / 6 : ℝ) * S12
    ring
  have hm2_term : (∑ i : Fin n, ∑ j : Fin n,
      G.pi i * ((1 / 6 : ℝ) * (escapeRate G i + escapeRate G j) * offDiagSq G i j +
        (1 / 6 : ℝ) * (∑ k : Fin n, offDiag G i k * escapeRate G k * offDiag G k j))) =
      (1 / 3 : ℝ) * S12 + (1 / 6 : ℝ) * S3 := by
    have hexp : ∀ i j : Fin n,
        G.pi i * ((1 / 6 : ℝ) * (escapeRate G i + escapeRate G j) * offDiagSq G i j +
          (1 / 6 : ℝ) * (∑ k : Fin n, offDiag G i k * escapeRate G k * offDiag G k j)) =
        (1 / 6 : ℝ) * (G.pi i * (escapeRate G i * offDiagSq G i j)) +
        (1 / 6 : ℝ) * (G.pi i * (escapeRate G j * offDiagSq G i j)) +
        (1 / 6 : ℝ) * (G.pi i * ∑ k : Fin n, offDiag G i k * escapeRate G k * offDiag G k j) := by
      intro i j; ring
    rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hexp i j))]
    simp only [Finset.sum_add_distrib]
    rw [hpull2, hpull2, hpull2, hSum_aB2, hSum_bB2, hSum_BaB]
    ring
  rw [hsum_eq]
  have hfull : (∑ i : Fin n, ∑ j : Fin n,
      G.pi i * (endpointCoeff3 G i j - (3 / 2 : ℝ) * genCube G i j)) =
      -coeffA3 G + (1 / 2 : ℝ) * S3 + (-(5 / 6 : ℝ) * S3 - (1 / 6 : ℝ) * S12) +
        ((1 / 3 : ℝ) * S12 + (1 / 6 : ℝ) * S3) := by
    rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by
      rw [hdecomp i j, mul_add, mul_add, mul_add]))]
    simp only [Finset.sum_add_distrib]
    rw [hA3_term, hdiag_term, hm1_term, hm2_term]
  rw [hfull, hH_eq]
  ring

/-! ### Remark 3.3: Reversible generators, birth-death chains, and the Ehrenfest generator -/

/-- Detailed balance (reversibility) of a generator `Q` with respect to `π`. -/
def IsReversible {n : ℕ} (G : FiniteGenerator n) : Prop :=
  ∀ i j : Fin n, G.pi i * G.q i j = G.pi j * G.q j i

/-- Remark 3.3: every reversible generator with at least one allowed transition has
`A_2(Q) > 0`, so the `t^3` regime cannot occur for reversible chains. -/
theorem reversible_coeffA2_pos {n : ℕ} (G : FiniteGenerator n) (hrev : IsReversible G)
    (hedge : ∃ i j : Fin n, i ≠ j ∧ 0 < G.q i j) : 0 < coeffA2 G := by
  obtain ⟨i, j, hij, hqij⟩ := hedge
  have hqji : 0 < G.q j i := by
    have hdb := hrev i j
    have hpi := G.pi_pos i
    have hpj := G.pi_pos j
    nlinarith
  have hB2_pos : 0 < offDiagSq G i i := by
    unfold offDiagSq matMul
    have hterm : 0 < offDiag G i j * offDiag G j i := by
      unfold offDiag
      rw [if_neg hij, if_neg (Ne.symm hij)]
      exact mul_pos hqij hqji
    have hle := Finset.single_le_sum
      (fun k _ => mul_nonneg (offDiag_nonneg G i k) (offDiag_nonneg G k i)) (Finset.mem_univ j)
    linarith
  have hi_pos : 0 < G.pi i * (4 * offDiagSq G i i +
      ∑ k : Fin n, if i ≠ k ∧ 0 < G.q i k then offDiagSq G i k else 0) := by
    have hsum_nn : 0 ≤ ∑ k : Fin n, if i ≠ k ∧ 0 < G.q i k then offDiagSq G i k else 0 :=
      Finset.sum_nonneg fun k _ => by split_ifs; exact offDiagSq_nonneg G i k; exact le_rfl
    have hpi := G.pi_pos i
    nlinarith
  have hle : G.pi i * (4 * offDiagSq G i i +
      ∑ k : Fin n, if i ≠ k ∧ 0 < G.q i k then offDiagSq G i k else 0) ≤
      ∑ u : Fin n, G.pi u * (4 * offDiagSq G u u +
        ∑ k : Fin n, if u ≠ k ∧ 0 < G.q u k then offDiagSq G u k else 0) := by
    apply Finset.single_le_sum (fun u _ =>
      mul_nonneg (le_of_lt (G.pi_pos u))
        (add_nonneg (mul_nonneg (by norm_num) (offDiagSq_nonneg G u u))
          (Finset.sum_nonneg fun k _ => by split_ifs; exact offDiagSq_nonneg G u k; exact le_rfl)))
      (Finset.mem_univ i)
  unfold coeffA2
  linarith

/-- Birth-death generator on `Fin (n + 1)` with birth rates `β`, death rates `δ`, and
stationary distribution `π` satisfying detailed balance. -/
def birthDeathGenerator (n : ℕ) (β δ π : Fin (n + 1) → ℝ)
    (hβ_nn : ∀ i, 0 ≤ β i) (hδ_nn : ∀ i, 0 ≤ δ i)
    (hβ_last : β (Fin.last n) = 0) (hδ_zero : δ 0 = 0)
    (hπ_pos : ∀ i, 0 < π i) (hπ_sum : ∑ i : Fin (n + 1), π i = 1)
    (hdb : ∀ i : Fin n, π i.castSucc * β i.castSucc = π i.succ * δ i.succ) :
    FiniteGenerator (n + 1) where
  q i j :=
    if j.val = i.val + 1 then β i
    else if i.val = j.val + 1 then δ i
    else if i = j then -(β i + δ i)
    else 0
  pi := π
  offDiag_nonneg := by
    intro i j hij
    split_ifs with h1 h2
    · exact hβ_nn i
    · exact hδ_nn i
    · exact le_rfl
  row_sum_zero := by
    intro i
    have hsplit : ∀ j : Fin (n + 1),
        (if j.val = i.val + 1 then β i
         else if i.val = j.val + 1 then δ i
         else if i = j then -(β i + δ i)
         else 0) =
        (if j.val = i.val + 1 then β i else 0) +
        (if i.val = j.val + 1 then δ i else 0) +
        (if j = i then -(β i + δ i) else 0) := by
      intro j
      by_cases h1 : j.val = i.val + 1
      · have h2 : i.val ≠ j.val + 1 := by omega
        have h3 : i ≠ j := fun hc => by subst hc; omega
        have h3' : j ≠ i := fun hc => h3 hc.symm
        simp only [if_pos h1, if_neg h2, if_neg h3, if_neg h3']
        ring
      · by_cases h2 : i.val = j.val + 1
        · have h3 : i ≠ j := fun hc => by subst hc; omega
          have h3' : j ≠ i := fun hc => h3 hc.symm
          simp only [if_neg h1, if_pos h2, if_neg h3, if_neg h3']
          ring
        · by_cases h3 : i = j
          · subst h3
            simp only [if_neg h1, ↓reduceIte]
            ring
          · have h3' : j ≠ i := fun hc => h3 hc.symm
            simp only [if_neg h1, if_neg h2, if_neg h3, if_neg h3']
            ring
    rw [Finset.sum_congr rfl (fun j _ => hsplit j), Finset.sum_add_distrib, Finset.sum_add_distrib]
    have s1 : (∑ j : Fin (n + 1), if j.val = i.val + 1 then β i else 0) = β i := by
      by_cases hlast : i = Fin.last n
      · subst hlast
        have hnone : ∀ j : Fin (n + 1), j.val ≠ (Fin.last n).val + 1 := by
          intro j; have := j.isLt; simp [Fin.last]; omega
        simp [hnone, hβ_last]
      · have hilt : i.val + 1 < n + 1 := by
          have := i.isLt
          have hne : i.val ≠ n := fun h => hlast (Fin.ext h)
          omega
        let j0 : Fin (n + 1) := ⟨i.val + 1, hilt⟩
        rw [Finset.sum_eq_single j0]
        · simp [j0]
        · intro j _ hjne
          rw [if_neg]
          intro hval
          exact hjne (Fin.ext hval)
        · intro h; exact absurd (Finset.mem_univ j0) h
    have s2 : (∑ j : Fin (n + 1), if i.val = j.val + 1 then δ i else 0) = δ i := by
      by_cases hzero : i = 0
      · subst hzero
        have hnone : ∀ j : Fin (n + 1), (0 : Fin (n + 1)).val ≠ j.val + 1 := by
          intro j; simp
        simp [hnone, hδ_zero]
      · have hipos : 0 < i.val := by
          have hne : i.val ≠ 0 := fun h => hzero (Fin.ext h)
          omega
        let j0 : Fin (n + 1) := ⟨i.val - 1, by omega⟩
        rw [Finset.sum_eq_single j0]
        · have : i.val = j0.val + 1 := by dsimp [j0]; omega
          rw [if_pos this]
        · intro j _ hjne
          rw [if_neg]
          intro hval
          exact hjne (Fin.ext (by dsimp [j0]; omega))
        · intro h; exact absurd (Finset.mem_univ j0) h
    have s3 : (∑ j : Fin (n + 1), if j = i then -(β i + δ i) else 0) = -(β i + δ i) := by simp
    rw [s1, s2, s3]
    ring
  pi_pos := hπ_pos
  pi_sum := hπ_sum
  stationary := by
    intro j
    have hsplit : ∀ i : Fin (n + 1),
        π i * (if j.val = i.val + 1 then β i
               else if i.val = j.val + 1 then δ i
               else if i = j then -(β i + δ i)
               else 0) =
        (if j.val = i.val + 1 then π i * β i else 0) +
        (if i.val = j.val + 1 then π i * δ i else 0) +
        (if i = j then -(π j * β j + π j * δ j) else 0) := by
      intro i
      by_cases h1 : j.val = i.val + 1
      · have h2 : i.val ≠ j.val + 1 := by omega
        have h3 : i ≠ j := fun hc => by subst hc; omega
        simp only [if_pos h1, if_neg h2, if_neg h3]
        ring
      · by_cases h2 : i.val = j.val + 1
        · have h3 : i ≠ j := fun hc => by subst hc; omega
          simp only [if_neg h1, if_pos h2, if_neg h3]
          ring
        · by_cases h3 : i = j
          · subst h3
            simp only [if_neg h1, ↓reduceIte]
            ring
          · simp only [if_neg h1, if_neg h2, if_neg h3]
            ring
    rw [Finset.sum_congr rfl (fun i _ => hsplit i), Finset.sum_add_distrib, Finset.sum_add_distrib]
    have s1 : (∑ i : Fin (n + 1), if j.val = i.val + 1 then π i * β i else 0) = π j * δ j := by
      by_cases hj0 : j = 0
      · subst hj0
        have hnone : ∀ i : Fin (n + 1), (0 : Fin (n + 1)).val ≠ i.val + 1 := by intro i; simp
        simp [hnone, hδ_zero]
      · have hjpos : 0 < j.val := by
          have : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
          omega
        let k : Fin n := ⟨j.val - 1, by omega⟩
        have hjk : k.succ = j := Fin.ext (by dsimp [k]; omega)
        rw [Finset.sum_eq_single k.castSucc]
        · have hval : j.val = k.castSucc.val + 1 := by dsimp [k]; omega
          rw [if_pos hval, hdb k, hjk]
        · intro i _ hine
          rw [if_neg]
          intro hval
          exact hine (Fin.ext (by dsimp [k]; omega))
        · intro h; exact absurd (Finset.mem_univ _) h
    have s2 : (∑ i : Fin (n + 1), if i.val = j.val + 1 then π i * δ i else 0) = π j * β j := by
      by_cases hjlast : j = Fin.last n
      · subst hjlast
        have hnone : ∀ i : Fin (n + 1), i.val ≠ (Fin.last n).val + 1 := by
          intro i; have := i.isLt; simp [Fin.last]; omega
        rw [hβ_last, mul_zero]
        apply Finset.sum_eq_zero; intro i _
        rw [if_neg (hnone i)]
      · have hjlt : j.val < n := by
          have := j.isLt
          have : j.val ≠ n := fun h => hjlast (Fin.ext h)
          omega
        let k : Fin n := ⟨j.val, hjlt⟩
        have hjk : k.castSucc = j := Fin.ext rfl
        rw [Finset.sum_eq_single k.succ]
        · have hval : k.succ.val = j.val + 1 := rfl
          rw [if_pos hval, ← hdb k, hjk]
        · intro i _ hine
          rw [if_neg]
          intro hval
          exact hine (Fin.ext (by dsimp [k]; omega))
        · intro h; exact absurd (Finset.mem_univ _) h
    have s3 : (∑ i : Fin (n + 1), if i = j then -(π j * β j + π j * δ j) else 0) =
        -(π j * β j + π j * δ j) := by simp
    rw [s1, s2, s3]
    ring

/-- Remark 3.3: exact `A_2` and `H` formulas for a birth-death generator. -/
theorem birthDeath_coeffA2_and_coeffH (n : ℕ) (β δ π : Fin (n + 1) → ℝ)
    (hβ_nn : ∀ i, 0 ≤ β i) (hδ_nn : ∀ i, 0 ≤ δ i)
    (hβ_last : β (Fin.last n) = 0) (hδ_zero : δ 0 = 0)
    (hπ_pos : ∀ i, 0 < π i) (hπ_sum : ∑ i : Fin (n + 1), π i = 1)
    (hdb : ∀ i : Fin n, π i.castSucc * β i.castSucc = π i.succ * δ i.succ) :
    let G := birthDeathGenerator n β δ π hβ_nn hδ_nn hβ_last hδ_zero hπ_pos hπ_sum hdb
    coeffA2 G =
      2 * ∑ k : Fin n,
        (π k.castSucc * β k.castSucc * δ k.succ + π k.succ * δ k.succ * β k.castSucc) ∧
    coeffH G =
      (1 / 6 : ℝ) * ∑ k : Fin n,
        π k.castSucc * β k.castSucc * ((β k.succ + δ k.succ) - (β k.castSucc + δ k.castSucc)) ^ 2 := by
  intro G
  have hesc : ∀ i : Fin (n + 1), escapeRate G i = β i + δ i := by
    intro i
    unfold escapeRate G birthDeathGenerator
    have h1 : i.val ≠ i.val + 1 := by omega
    simp [h1]
  have hoff_step : ∀ i j : Fin (n + 1),
      offDiag G i j = (if j.val = i.val + 1 then β i else 0) +
        (if i.val = j.val + 1 then δ i else 0) := by
    intro i j
    unfold offDiag G birthDeathGenerator
    by_cases hij : i = j
    · subst hij
      have h1 : i.val ≠ i.val + 1 := by omega
      simp [h1]
    · rw [if_neg hij]
      by_cases h1 : j.val = i.val + 1
      · have h2 : i.val ≠ j.val + 1 := by omega
        simp only [if_pos h1, if_neg h2]
        ring
      · by_cases h2 : i.val = j.val + 1
        · simp only [if_neg h1, if_pos h2]
          ring
        · simp only [if_neg h1, if_neg h2, if_neg hij]
          ring
  -- No two-step shortcuts in a birth-death chain: |i - j| = 1 forbids (B^2)_{ij} > 0
  have hno_short : ∀ i j : Fin (n + 1), i ≠ j → 0 < G.q i j → offDiagSq G i j = 0 := by
    intro i j hij hq
    have hstep_ij : j.val = i.val + 1 ∨ i.val = j.val + 1 := by
      unfold G birthDeathGenerator at hq
      by_cases h1 : j.val = i.val + 1
      · exact Or.inl h1
      · by_cases h2 : i.val = j.val + 1
        · exact Or.inr h2
        · simp [h1, h2, hij] at hq
    unfold offDiagSq matMul
    apply Finset.sum_eq_zero
    intro k _
    rw [hoff_step i k, hoff_step k j]
    split_ifs <;> first | omega | ring
  -- Compute ∑_i π_i (B^2)_{ii}
  have hB2_sum : ∑ i : Fin (n + 1), π i * offDiagSq G i i =
      ∑ k : Fin n,
        (π k.castSucc * β k.castSucc * δ k.succ + π k.succ * δ k.succ * β k.castSucc) := by
    have h1 : ∀ i : Fin (n + 1),
        π i * offDiagSq G i i =
          (∑ j : Fin (n + 1), if j.val = i.val + 1 then π i * β i * δ j else 0) +
          (∑ j : Fin (n + 1), if i.val = j.val + 1 then π i * δ i * β j else 0) := by
      intro i
      unfold offDiagSq matMul
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [hoff_step i j, hoff_step j i]
      by_cases h1 : j.val = i.val + 1
      · have h2 : i.val ≠ j.val + 1 := by omega
        simp only [if_pos h1, if_neg h2]; ring
      · by_cases h2 : i.val = j.val + 1
        · simp only [if_neg h1, if_pos h2]; ring
        · simp only [if_neg h1, if_neg h2]; ring
    rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_add_distrib]
    have sA : (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        if j.val = i.val + 1 then π i * β i * δ j else 0) =
        ∑ k : Fin n, π k.castSucc * β k.castSucc * δ k.succ := by
      rw [Fin.sum_univ_castSucc]
      have hlast : (∑ j : Fin (n + 1),
          if j.val = (Fin.last n).val + 1 then π (Fin.last n) * β (Fin.last n) * δ j else 0) = 0 := by
        apply Finset.sum_eq_zero; intro j _
        rw [if_neg]; have := j.isLt; simp [Fin.last]; omega
      rw [hlast, add_zero]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_eq_single k.succ]
      · simp
      · intro j _ hjne; rw [if_neg]; intro hv; exact hjne (Fin.ext hv)
      · intro h; exact absurd (Finset.mem_univ _) h
    have sB : (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        if i.val = j.val + 1 then π i * δ i * β j else 0) =
        ∑ k : Fin n, π k.succ * δ k.succ * β k.castSucc := by
      rw [Fin.sum_univ_succ]
      have hzero : (∑ j : Fin (n + 1),
          if (0 : Fin (n + 1)).val = j.val + 1 then π 0 * δ 0 * β j else 0) = 0 := by
        apply Finset.sum_eq_zero; intro j _; simp
      rw [hzero, zero_add]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_eq_single k.castSucc]
      · simp
      · intro j _ hjne; rw [if_neg]; intro hv
        exact hjne (Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc] at hv ⊢; omega))
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [sA, sB, Finset.sum_add_distrib]
  constructor
  · unfold coeffA2
    have hsimp : ∀ i : Fin (n + 1),
        G.pi i * (4 * offDiagSq G i i +
          ∑ j : Fin (n + 1), if i ≠ j ∧ 0 < G.q i j then offDiagSq G i j else 0) =
        4 * (π i * offDiagSq G i i) := by
      intro i
      have hs : ∑ j : Fin (n + 1),
          (if i ≠ j ∧ 0 < G.q i j then offDiagSq G i j else 0) = 0 := by
        apply Finset.sum_eq_zero; intro j _
        split_ifs with h
        · exact hno_short i j h.1 h.2
        · rfl
      rw [hs]; change π i * (4 * offDiagSq G i i + 0) = 4 * (π i * offDiagSq G i i); ring
    rw [Finset.sum_congr rfl (fun i _ => hsimp i), ← Finset.mul_sum, hB2_sum]
    ring
  · unfold coeffH
    have h1 : ∀ i j : Fin (n + 1),
        G.pi i * offDiag G i j * (escapeRate G i - escapeRate G j) ^ 2 =
          (if j.val = i.val + 1 then π i * β i * ((β j + δ j) - (β i + δ i)) ^ 2 else 0) +
          (if i.val = j.val + 1 then π i * δ i * ((β i + δ i) - (β j + δ j)) ^ 2 else 0) := by
      intro i j
      rw [hoff_step i j, hesc i, hesc j]
      change π i * ((if j.val = i.val + 1 then β i else 0) +
        (if i.val = j.val + 1 then δ i else 0)) * (β i + δ i - (β j + δ j)) ^ 2 = _
      by_cases h1 : j.val = i.val + 1
      · have h2 : i.val ≠ j.val + 1 := by omega
        simp only [if_pos h1, if_neg h2]; ring
      · by_cases h2 : i.val = j.val + 1
        · simp only [if_neg h1, if_pos h2]; ring
        · simp only [if_neg h1, if_neg h2]; ring
    rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => h1 i j))]
    simp only [Finset.sum_add_distrib]
    have sA : (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        if j.val = i.val + 1 then π i * β i * ((β j + δ j) - (β i + δ i)) ^ 2 else 0) =
        ∑ k : Fin n, π k.castSucc * β k.castSucc *
          ((β k.succ + δ k.succ) - (β k.castSucc + δ k.castSucc)) ^ 2 := by
      rw [Fin.sum_univ_castSucc]
      have hlast : (∑ j : Fin (n + 1),
          if j.val = (Fin.last n).val + 1 then
            π (Fin.last n) * β (Fin.last n) * ((β j + δ j) - (β (Fin.last n) + δ (Fin.last n))) ^ 2
          else 0) = 0 := by
        apply Finset.sum_eq_zero; intro j _
        rw [if_neg]; have := j.isLt; simp [Fin.last]; omega
      rw [hlast, add_zero]
      apply Finset.sum_congr rfl; intro k _
      rw [Finset.sum_eq_single k.succ]
      · simp
      · intro j _ hjne; rw [if_neg]; intro hv; exact hjne (Fin.ext hv)
      · intro h; exact absurd (Finset.mem_univ _) h
    have sB : (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        if i.val = j.val + 1 then π i * δ i * ((β i + δ i) - (β j + δ j)) ^ 2 else 0) =
        ∑ k : Fin n, π k.castSucc * β k.castSucc *
          ((β k.succ + δ k.succ) - (β k.castSucc + δ k.castSucc)) ^ 2 := by
      rw [Fin.sum_univ_succ]
      have hzero : (∑ j : Fin (n + 1),
          if (0 : Fin (n + 1)).val = j.val + 1 then
            π 0 * δ 0 * ((β 0 + δ 0) - (β j + δ j)) ^ 2
          else 0) = 0 := by
        apply Finset.sum_eq_zero; intro j _; simp
      rw [hzero, zero_add]
      apply Finset.sum_congr rfl; intro k _
      rw [Finset.sum_eq_single k.castSucc]
      · simp [← hdb k]
      · intro j _ hjne; rw [if_neg]; intro hv
        exact hjne (Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc] at hv ⊢; omega))
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [sA, sB]
    ring

/-! ### Ehrenfest generator specialization (`A_2 = Ω(Ω+1)`, `H = 0`) -/

lemma sum_choose_real (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) = (2 : ℝ) ^ n := by
  have h := Nat.sum_range_choose n
  exact_mod_cast h

lemma sum_choose_mul_compl (n : ℕ) :
    4 * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (i : ℝ) * ((n : ℝ) - (i : ℝ)) =
      (n : ℝ) * ((n : ℝ) - 1) * (2 : ℝ) ^ n := by
  -- Use the binomial identity C(n, i) * i * (n - i) = n * (n - 1) * C(n - 2, i - 1)
  cases n with
  | zero => simp
  | succ m =>
    cases m with
    | zero =>
      simp [Finset.sum_range_succ]
    | succ k =>
      have hident : ∀ i ∈ Finset.range (k + 3),
          ((k + 2).choose i : ℝ) * (i : ℝ) * (((k + 2 : ℕ) : ℝ) - (i : ℝ)) =
            if 1 ≤ i ∧ i ≤ k + 1 then
              (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) * (k.choose (i - 1) : ℝ)
            else 0 := by
        intro i hi
        have hilt : i ≤ k + 2 := by have := Finset.mem_range.mp hi; omega
        by_cases hmid : 1 ≤ i ∧ i ≤ k + 1
        · rw [if_pos hmid]
          obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
          have hjle : j ≤ k := by omega
          have h1 : (k + 2).choose (j + 1) * (j + 1) = (k + 2) * (k + 1).choose j := by
            have := Nat.add_one_mul_choose_eq (k + 1) j
            linarith
          have h2 : (k + 1).choose j * (k + 1 - j) = (k + 1) * k.choose j := by
            have hsym1 := Nat.choose_symm (show j ≤ k + 1 by omega)
            have hsym2 := Nat.choose_symm hjle
            have hstep := Nat.add_one_mul_choose_eq k (k - j)
            have hsub : k - j + 1 = k + 1 - j := by omega
            rw [hsub, hsym1, hsym2] at hstep
            linarith
          have hnat : (k + 2).choose (j + 1) * (j + 1) * (k + 2 - (j + 1)) =
              (k + 2) * (k + 1) * k.choose j := by
            have hsub : k + 2 - (j + 1) = k + 1 - j := by omega
            rw [hsub, h1]
            calc (k + 2) * (k + 1).choose j * (k + 1 - j)
                = (k + 2) * ((k + 1).choose j * (k + 1 - j)) := by ring
              _ = (k + 2) * ((k + 1) * k.choose j) := by rw [h2]
              _ = (k + 2) * (k + 1) * k.choose j := by ring
          have hcast : ((k + 2).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) *
              (((k + 2 - (j + 1) : ℕ) : ℝ)) =
              ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * (k.choose j : ℝ) := by
            exact_mod_cast hnat
          rw [Nat.cast_sub (by omega)] at hcast
          simpa using hcast
        · rw [if_neg hmid]
          have hborder : i = 0 ∨ i = k + 2 := by omega
          rcases hborder with rfl | rfl <;> simp
      rw [Finset.sum_congr rfl hident]
      have hshift : (∑ i ∈ Finset.range (k + 3),
          if 1 ≤ i ∧ i ≤ k + 1 then
            (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) * (k.choose (i - 1) : ℝ)
          else 0) =
          (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) *
            ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) := by
        rw [Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_filter] at hi
          rw [Finset.mem_range]; omega
        · intro i1 hi1 i2 hi2 heq
          rw [Finset.mem_filter] at hi1 hi2
          omega
        · intro j hj
          rw [Finset.mem_range] at hj
          refine ⟨j + 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
        · intro i _; rfl
      rw [hshift, sum_choose_real k]
      push_cast
      rw [pow_succ, pow_succ]
      ring

/-- Stationary symmetric Ehrenfest generator on `Fin (Ω + 1)` (Eq. `eq:rates`, Remark 3.3). -/
def ehrenfestGenerator (Ω : ℕ) : FiniteGenerator (Ω + 1) :=
  birthDeathGenerator Ω
    (fun i => ((Ω - i.val : ℕ) : ℝ))
    (fun i => (i.val : ℝ))
    (fun i => (Ω.choose i.val : ℝ) / (2 : ℝ) ^ Ω)
    (fun _ => Nat.cast_nonneg _)
    (fun _ => Nat.cast_nonneg _)
    (by simp [Fin.last])
    (by simp)
    (fun i => div_pos (Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_of_lt_succ i.isLt))) (by positivity))
    (by
      simp only [div_eq_mul_inv]
      rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun k => (Ω.choose k : ℝ)) (Ω + 1),
        sum_choose_real Ω]
      have h2 : (2 : ℝ) ^ Ω ≠ 0 := by positivity
      exact mul_inv_cancel₀ h2)
    (by
      intro i
      have hchoose : Ω.choose i.val * (Ω - i.val) = Ω.choose (i.val + 1) * (i.val + 1) :=
        (Nat.choose_succ_right_eq Ω i.val).symm
      have hcast : (Ω.choose i.val : ℝ) * ((Ω - i.val : ℕ) : ℝ) =
          (Ω.choose (i.val + 1) : ℝ) * ((i.val + 1 : ℕ) : ℝ) := by
        exact_mod_cast hchoose
      simp only [Fin.val_castSucc, Fin.val_succ]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, hcast])

/-- Section 3 & Remark 3.3: the stationary Ehrenfest chain of size `Ω` has constant
escape rate `Ω`, activity `ā = Ω`, zero holding-time loss `H = 0`, and quadratic
alias coefficient `A_2 = Ω (Ω + 1)`. -/
theorem ehrenfestGenerator_invariants (Ω : ℕ) :
    (∀ i : Fin (Ω + 1), escapeRate (ehrenfestGenerator Ω) i = (Ω : ℝ)) ∧
    activity (ehrenfestGenerator Ω) = (Ω : ℝ) ∧
    coeffH (ehrenfestGenerator Ω) = 0 ∧
    coeffA2 (ehrenfestGenerator Ω) = (Ω : ℝ) * ((Ω : ℝ) + 1) := by
  have hesc : ∀ i : Fin (Ω + 1), escapeRate (ehrenfestGenerator Ω) i = (Ω : ℝ) := by
    intro i
    unfold escapeRate ehrenfestGenerator birthDeathGenerator
    have h1 : i.val ≠ i.val + 1 := by omega
    simp only [h1, ↓reduceIte]
    have hle : i.val ≤ Ω := Nat.le_of_lt_succ i.isLt
    rw [Nat.cast_sub hle]
    ring
  have hact : activity (ehrenfestGenerator Ω) = (Ω : ℝ) := by
    unfold activity
    rw [Finset.sum_congr rfl (fun i _ => by rw [hesc i]), ← Finset.sum_mul,
      (ehrenfestGenerator Ω).pi_sum, one_mul]
  have hbd := birthDeath_coeffA2_and_coeffH Ω
    (fun i => ((Ω - i.val : ℕ) : ℝ))
    (fun i => (i.val : ℝ))
    (fun i => (Ω.choose i.val : ℝ) / (2 : ℝ) ^ Ω)
    (fun _ => Nat.cast_nonneg _)
    (fun _ => Nat.cast_nonneg _)
    (by simp [Fin.last])
    (by simp)
    (fun i => div_pos (Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_of_lt_succ i.isLt))) (by positivity))
    (by
      simp only [div_eq_mul_inv]
      rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun k => (Ω.choose k : ℝ)) (Ω + 1),
        sum_choose_real Ω]
      have h2 : (2 : ℝ) ^ Ω ≠ 0 := by positivity
      exact mul_inv_cancel₀ h2)
    (by
      intro i
      have hchoose : Ω.choose i.val * (Ω - i.val) = Ω.choose (i.val + 1) * (i.val + 1) :=
        (Nat.choose_succ_right_eq Ω i.val).symm
      have hcast : (Ω.choose i.val : ℝ) * ((Ω - i.val : ℕ) : ℝ) =
          (Ω.choose (i.val + 1) : ℝ) * ((i.val + 1 : ℕ) : ℝ) := by
        exact_mod_cast hchoose
      simp only [Fin.val_castSucc, Fin.val_succ]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, hcast])
  have hH : coeffH (ehrenfestGenerator Ω) = 0 := by
    change coeffH (birthDeathGenerator Ω _ _ _ _ _ _ _ _ _ _) = 0
    rw [hbd.2]
    have hzero : ∀ k : Fin Ω,
        (((Ω - k.succ.val : ℕ) : ℝ) + (k.succ.val : ℝ)) -
          (((Ω - k.castSucc.val : ℕ) : ℝ) + (k.castSucc.val : ℝ)) = 0 := by
      intro k
      rw [Nat.cast_sub (Nat.le_of_lt_succ k.succ.isLt),
        Nat.cast_sub (Nat.le_of_lt_succ k.castSucc.isLt)]
      ring
    have hsum0 : ∑ k : Fin Ω,
        ((Ω.choose k.castSucc.val : ℝ) / (2 : ℝ) ^ Ω) * ((Ω - k.castSucc.val : ℕ) : ℝ) *
          ((((Ω - k.succ.val : ℕ) : ℝ) + (k.succ.val : ℝ)) -
            (((Ω - k.castSucc.val : ℕ) : ℝ) + (k.castSucc.val : ℝ))) ^ 2 = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      rw [hzero k]; ring
    rw [hsum0, mul_zero]
  have hA2 : coeffA2 (ehrenfestGenerator Ω) = (Ω : ℝ) * ((Ω : ℝ) + 1) := by
    change coeffA2 (birthDeathGenerator Ω _ _ _ _ _ _ _ _ _ _) = (Ω : ℝ) * ((Ω : ℝ) + 1)
    rw [hbd.1]
    -- Use detailed balance: both terms in the sum over k ∈ Fin Ω equal π_k β_k (k + 1) + π_k β_k (Ω - k)
    have hterm : ∀ k : Fin Ω,
        ((Ω.choose k.castSucc.val : ℝ) / (2 : ℝ) ^ Ω) * ((Ω - k.castSucc.val : ℕ) : ℝ) *
            (k.succ.val : ℝ) +
          ((Ω.choose k.succ.val : ℝ) / (2 : ℝ) ^ Ω) * (k.succ.val : ℝ) *
            ((Ω - k.castSucc.val : ℕ) : ℝ) =
        ((Ω.choose k.castSucc.val : ℝ) / (2 : ℝ) ^ Ω) *
          (((Ω : ℝ) - (k.val : ℝ)) * ((k.val : ℝ) + 1)) +
        ((Ω.choose k.succ.val : ℝ) / (2 : ℝ) ^ Ω) *
          (((k.val : ℝ) + 1) * ((Ω : ℝ) - (k.val : ℝ))) := by
      intro k
      have hk : k.val ≤ Ω := le_of_lt k.isLt
      simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_sub hk, Nat.cast_add, Nat.cast_one]
      ring
    rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_add_distrib]
    -- Re-index both sums over Fin (Ω + 1) (missing boundary terms are 0!)
    have hsum1 :
        (∑ k : Fin Ω, ((Ω.choose k.castSucc.val : ℝ) / (2 : ℝ) ^ Ω) *
            (((Ω : ℝ) - (k.val : ℝ)) * ((k.val : ℝ) + 1))) =
        ∑ i : Fin (Ω + 1), ((Ω.choose i.val : ℝ) / (2 : ℝ) ^ Ω) *
            (((Ω : ℝ) - (i.val : ℝ)) * ((i.val : ℝ) + 1)) := by
      rw [Fin.sum_univ_castSucc]
      simp [Fin.last]
    have hsum2 :
        (∑ k : Fin Ω, ((Ω.choose k.succ.val : ℝ) / (2 : ℝ) ^ Ω) *
            (((k.val : ℝ) + 1) * ((Ω : ℝ) - (k.val : ℝ)))) =
        ∑ i : Fin (Ω + 1), ((Ω.choose i.val : ℝ) / (2 : ℝ) ^ Ω) *
            ((i.val : ℝ) * ((Ω : ℝ) - (i.val : ℝ) + 1)) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.cast_zero, zero_mul, mul_zero, zero_add]
      apply Finset.sum_congr rfl
      intro k _
      simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
      ring
    rw [hsum1, hsum2, ← Finset.sum_add_distrib]
    have hcomb : ∀ i : Fin (Ω + 1),
        ((Ω.choose i.val : ℝ) / (2 : ℝ) ^ Ω) * (((Ω : ℝ) - (i.val : ℝ)) * ((i.val : ℝ) + 1)) +
          ((Ω.choose i.val : ℝ) / (2 : ℝ) ^ Ω) * ((i.val : ℝ) * ((Ω : ℝ) - (i.val : ℝ) + 1)) =
        ((Ω : ℝ) / (2 : ℝ) ^ Ω) * (Ω.choose i.val : ℝ) +
          (2 / (2 : ℝ) ^ Ω) * ((Ω.choose i.val : ℝ) * (i.val : ℝ) * ((Ω : ℝ) - (i.val : ℝ))) := by
      intro i; ring
    rw [Finset.sum_congr rfl (fun i _ => hcomb i), Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun k => (Ω.choose k : ℝ)) (Ω + 1),
      Fin.sum_univ_eq_sum_range
        (fun k => (Ω.choose k : ℝ) * (k : ℝ) * ((Ω : ℝ) - (k : ℝ))) (Ω + 1)]
    have hs1 := sum_choose_real Ω
    have hs2 := sum_choose_mul_compl Ω
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ Ω := by positivity
    have h2ne : (2 : ℝ) ^ Ω ≠ 0 := ne_of_gt h2pos
    have hs2' : ∑ i ∈ Finset.range (Ω + 1),
        (Ω.choose i : ℝ) * (i : ℝ) * ((Ω : ℝ) - (i : ℝ)) =
        (Ω : ℝ) * ((Ω : ℝ) - 1) * (2 : ℝ) ^ Ω / 4 := by
      linarith
    rw [hs1, hs2']
    field_simp
    ring
  exact ⟨hesc, hact, hH, hA2⟩

/-! ### Heterogeneous three-cycle `(1, 2, 3)` witness (Section 3) -/

/-- Heterogeneous directed 3-cycle with rates `(1, 2, 3)` and stationary law `(6/11, 3/11, 2/11)`. -/
def threeCycle123Q (i j : Fin 3) : ℝ :=
  match i.val, j.val with
  | 0, 0 => -1
  | 0, 1 => 1
  | 1, 1 => -2
  | 1, 2 => 2
  | 2, 2 => -3
  | 2, 0 => 3
  | _, _ => 0

def threeCycle123Pi (i : Fin 3) : ℝ :=
  match i.val with
  | 0 => 6 / 11
  | 1 => 3 / 11
  | _ => 2 / 11

def threeCycle123 : FiniteGenerator 3 where
  q := threeCycle123Q
  pi := threeCycle123Pi
  offDiag_nonneg := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> (try exact absurd rfl hij) <;>
      simp [threeCycle123Q] <;> norm_num
  row_sum_zero := by
    intro i
    fin_cases i <;> simp [Fin.sum_univ_three, threeCycle123Q] <;> norm_num
  pi_pos := by
    intro i
    fin_cases i <;> simp [threeCycle123Pi] <;> norm_num
  pi_sum := by
    simp [Fin.sum_univ_three, threeCycle123Pi]
    norm_num
  stationary := by
    intro j
    fin_cases j <;> simp [Fin.sum_univ_three, threeCycle123Q, threeCycle123Pi] <;> norm_num

/-- Section 3 witness: for the heterogeneous 3-cycle with rates `(1, 2, 3)`,
`ā = 18/11`, `A_2 = 0`, `A_3 = 9`, `H = 3/11`, and `A_3 + H = 102/11`. -/
theorem threeCycle123_witness :
    activity threeCycle123 = 18 / 11 ∧
    coeffA2 threeCycle123 = 0 ∧
    coeffA3 threeCycle123 = 9 ∧
    coeffH threeCycle123 = 3 / 11 ∧
    coeffA3 threeCycle123 + coeffH threeCycle123 = 102 / 11 := by
  have hact : activity threeCycle123 = 18 / 11 := by
    unfold activity escapeRate threeCycle123
    simp [Fin.sum_univ_three, threeCycle123Q, threeCycle123Pi]
    norm_num
  have hB2 : ∀ i j : Fin 3, offDiagSq threeCycle123 i j =
      match i.val, j.val with
      | 0, 2 => 2
      | 1, 0 => 6
      | 2, 1 => 3
      | _, _ => 0 := by
    intro i j
    unfold offDiagSq matMul offDiag threeCycle123
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_three, threeCycle123Q] <;> norm_num
  have hB3 : ∀ i j : Fin 3, offDiagCube threeCycle123 i j =
      if i = j then 6 else 0 := by
    intro i j
    unfold offDiagCube matMul offDiag
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.sum_univ_three, hB2] <;>
      simp [threeCycle123, threeCycle123Q] <;> norm_num
  have hA2 : coeffA2 threeCycle123 = 0 := by
    unfold coeffA2
    simp only [Fin.sum_univ_three, hB2]
    simp [threeCycle123, threeCycle123Q, threeCycle123Pi]
  have hA3 : coeffA3 threeCycle123 = 9 := by
    unfold coeffA3
    have hdiag : ∀ i j : Fin 3,
        (if walkLenCap3 threeCycle123 i j < 3 then
          threeCycle123.pi i * ((3 - walkLenCap3 threeCycle123 i j : ℕ) : ℝ) ^ 2 *
            offDiagCube threeCycle123 i j
        else 0) = if j = i then threeCycle123.pi i * 54 else 0 := by
      intro i j
      rw [hB3 i j]
      by_cases hij : i = j
      · subst hij
        have hw : walkLenCap3 threeCycle123 i i = 0 := if_pos rfl
        rw [hw]
        simp
        ring
      · have hji : j ≠ i := fun h => hij h.symm
        simp [hij, hji]
    rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hdiag i j))]
    simp [Fin.sum_univ_three, threeCycle123, threeCycle123Pi]
    norm_num
  have hH : coeffH threeCycle123 = 3 / 11 := by
    unfold coeffH offDiag escapeRate threeCycle123
    simp [Fin.sum_univ_three, threeCycle123Q, threeCycle123Pi]
    norm_num
  refine ⟨hact, hA2, hA3, hH, ?_⟩
  rw [hA3, hH]
  norm_num

end SampledClock

end
