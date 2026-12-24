module

public import Mathlib
public import TwistedClifford.Controls

@[expose] public section

/-!
# The sixteen products of a Clifford family: traces, basis, conjugacy

A Clifford family is four pairwise anticommuting `4 × 4` complex matrices with squares
`+1, +1, +1, -1` (`IsCliffordFamily`). No form enters before the last section of this file.

* `trace_cprod_aux` (statement 13): a product `cprod E S` with `S` nonempty has trace `0`,
  because some member anticommutes with it (`trace_zero_of_anti`).
* `trace_mul_cprod`, `cprod_sq`, `cprod_indep`, `cprod_basis_aux` (statement 12): the trace of
  `cprod E S * cprod E T` is `0` for `S ≠ T`, and each product squares to `1` or `-1`. Hence the
  sixteen products are linearly independent, and sixteen independent matrices span the
  `16`-dimensional space of `4 × 4` matrices.
* `joint_basis`, `normal_form`, `pauli_aux` (statement 14): `I • (E 0 * E 1)` and `E 2 * E 3` are
  commuting involutions. A joint eigenvector `w` with both eigenvalues `1` gives the basis
  `w, E 0 w, E 2 w, E 0 (E 2 w)`, in which the members have the fixed matrices `stdM`. Every
  Clifford family is thus conjugate to `stdM`, and two families are conjugate to each other.

The lemmas `cf_*` state the relations of a family as rewrite rules; the lemmas `cp_*` and `eps_*`
evaluate `cprod` and the reversal sign `eps` on each of the sixteen subsets of `Fin 4`; the
macros `tc_simp` and `tca_simp` bring a word in the members to increasing order.
-/

namespace TwistedClifford

open Matrix Complex

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

noncomputable section

/-! ### Case lists -/

theorem fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  revert i
  decide

theorem finset_cases (S : Finset (Fin 4)) :
    S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {2} ∨ S = {3} ∨ S = {0, 1} ∨ S = {0, 2} ∨ S = {0, 3} ∨ S = {1, 2} ∨ S = {1, 3} ∨ S = {2, 3} ∨ S = {0, 1, 2} ∨ S = {0, 1, 3} ∨ S = {0, 2, 3} ∨ S = {1, 2, 3} ∨ S = {0, 1, 2, 3} := by
  by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
    by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
  first
    | (left; ext i; rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp [h0, h1, h2, h3]; done)
    | (right; left; ext i; rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp [h0, h1, h2, h3]; done)
    | (right; right; left; ext i; rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp [h0, h1, h2, h3]; done)
    | (right; right; right; left; ext i; rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp [h0, h1, h2, h3]; done)
    | (right; right; right; right; left; ext i; rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp [h0, h1, h2, h3]; done)
    | (right; right; right; right; right; left; ext i; rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp [h0, h1, h2, h3]; done)
    | (right; right; right; right; right; right; left; ext i; rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp [h0, h1, h2, h3]; done)
    | (right; right; right; right; right; right; right; left; ext i; rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp [h0, h1, h2, h3]; done)
    | (right; right; right; right; right; right; right; right; left; ext i; rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp [h0, h1, h2, h3]; done)
    | (right; right; right; right; right; right; right; right; right; left; ext i; rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp [h0, h1, h2, h3]; done)
    | (right; right; right; right; right; right; right; right; right; right; left; ext i; rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp [h0, h1, h2, h3]; done)
    | (right; right; right; right; right; right; right; right; right; right; right; left; ext i; rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp [h0, h1, h2, h3]; done)
    | (right; right; right; right; right; right; right; right; right; right; right; right; left; ext i; rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp [h0, h1, h2, h3]; done)
    | (right; right; right; right; right; right; right; right; right; right; right; right; right; left; ext i; rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp [h0, h1, h2, h3]; done)
    | (right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; ext i; rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp [h0, h1, h2, h3]; done)
    | (right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; ext i; rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp [h0, h1, h2, h3]; done)

/-! ### The relations of a Clifford family, as rewrite rules -/

theorem cf_anti {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E) {i j : Fin 4} (hij : i ≠ j) :
    E i * E j = -(E j * E i) := eq_neg_of_add_eq_zero_left (h.2 i j hij)

theorem cf_a10 {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E) :
    E 1 * E 0 = -(E 0 * E 1) := cf_anti h (by decide)

theorem cf_a10' {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E) (z : Matrix (Fin 4) (Fin 4) ℂ) :
    E 1 * (E 0 * z) = -(E 0 * (E 1 * z)) := assoc_anti (cf_a10 h) z

theorem cf_a20 {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E) :
    E 2 * E 0 = -(E 0 * E 2) := cf_anti h (by decide)

theorem cf_a20' {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E) (z : Matrix (Fin 4) (Fin 4) ℂ) :
    E 2 * (E 0 * z) = -(E 0 * (E 2 * z)) := assoc_anti (cf_a20 h) z

theorem cf_a30 {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E) :
    E 3 * E 0 = -(E 0 * E 3) := cf_anti h (by decide)

theorem cf_a30' {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E) (z : Matrix (Fin 4) (Fin 4) ℂ) :
    E 3 * (E 0 * z) = -(E 0 * (E 3 * z)) := assoc_anti (cf_a30 h) z

theorem cf_a21 {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E) :
    E 2 * E 1 = -(E 1 * E 2) := cf_anti h (by decide)

theorem cf_a21' {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E) (z : Matrix (Fin 4) (Fin 4) ℂ) :
    E 2 * (E 1 * z) = -(E 1 * (E 2 * z)) := assoc_anti (cf_a21 h) z

theorem cf_a31 {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E) :
    E 3 * E 1 = -(E 1 * E 3) := cf_anti h (by decide)

theorem cf_a31' {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E) (z : Matrix (Fin 4) (Fin 4) ℂ) :
    E 3 * (E 1 * z) = -(E 1 * (E 3 * z)) := assoc_anti (cf_a31 h) z

theorem cf_a32 {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E) :
    E 3 * E 2 = -(E 2 * E 3) := cf_anti h (by decide)

theorem cf_a32' {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E) (z : Matrix (Fin 4) (Fin 4) ℂ) :
    E 3 * (E 2 * z) = -(E 2 * (E 3 * z)) := assoc_anti (cf_a32 h) z

theorem cf_q0 {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E) : E 0 * E 0 = 1 := by
  rw [h.1 0, eta_zero, one_smul]

theorem cf_q0' {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E) (z : Matrix (Fin 4) (Fin 4) ℂ) :
    E 0 * (E 0 * z) = z := by
  rw [← mul_assoc, cf_q0 h, one_mul]

theorem cf_q1 {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E) : E 1 * E 1 = 1 := by
  rw [h.1 1, eta_one, one_smul]

theorem cf_q1' {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E) (z : Matrix (Fin 4) (Fin 4) ℂ) :
    E 1 * (E 1 * z) = z := by
  rw [← mul_assoc, cf_q1 h, one_mul]

theorem cf_q2 {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E) : E 2 * E 2 = 1 := by
  rw [h.1 2, eta_two, one_smul]

theorem cf_q2' {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E) (z : Matrix (Fin 4) (Fin 4) ℂ) :
    E 2 * (E 2 * z) = z := by
  rw [← mul_assoc, cf_q2 h, one_mul]

theorem cf_q3 {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E) : E 3 * E 3 = -1 := by
  rw [h.1 3, eta_three, neg_smul, one_smul]

theorem cf_q3' {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E) (z : Matrix (Fin 4) (Fin 4) ℂ) :
    E 3 * (E 3 * z) = -z := by
  rw [← mul_assoc, cf_q3 h, neg_mul, one_mul]

/-! ### The sixteen products, evaluated -/

theorem cp_e (E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) : cprod E ∅ = 1 := by
  simp [cprod]

theorem cp_0 (E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) : cprod E {0} = E 0 := by
  simp [cprod]

theorem cp_1 (E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) : cprod E {1} = E 1 := by
  simp [cprod]

theorem cp_2 (E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) : cprod E {2} = E 2 := by
  simp [cprod]

theorem cp_3 (E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) : cprod E {3} = E 3 := by
  simp [cprod]

theorem cp_01 (E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) : cprod E {0, 1} = E 0 * E 1 := by
  simp [cprod]

theorem cp_02 (E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) : cprod E {0, 2} = E 0 * E 2 := by
  simp [cprod]

theorem cp_03 (E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) : cprod E {0, 3} = E 0 * E 3 := by
  simp [cprod]

theorem cp_12 (E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) : cprod E {1, 2} = E 1 * E 2 := by
  simp [cprod]

theorem cp_13 (E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) : cprod E {1, 3} = E 1 * E 3 := by
  simp [cprod]

theorem cp_23 (E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) : cprod E {2, 3} = E 2 * E 3 := by
  simp [cprod]

theorem cp_012 (E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) : cprod E {0, 1, 2} = E 0 * E 1 * E 2 := by
  simp [cprod]

theorem cp_013 (E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) : cprod E {0, 1, 3} = E 0 * E 1 * E 3 := by
  simp [cprod]

theorem cp_023 (E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) : cprod E {0, 2, 3} = E 0 * E 2 * E 3 := by
  simp [cprod]

theorem cp_123 (E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) : cprod E {1, 2, 3} = E 1 * E 2 * E 3 := by
  simp [cprod]

theorem cp_0123 (E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) : cprod E {0, 1, 2, 3} = E 0 * E 1 * E 2 * E 3 := by
  simp [cprod]

/-- The sign of the reversal of a product: `-1` on two or three members, `1` otherwise. -/
def eps (S : Finset (Fin 4)) : ℂ := if S.card = 2 ∨ S.card = 3 then -1 else 1

theorem eps_e : eps ∅ = 1 := by
  unfold eps
  exact ite_eq_right (by decide)

theorem eps_0 : eps {0} = 1 := by
  unfold eps
  exact ite_eq_right (by decide)

theorem eps_1 : eps {1} = 1 := by
  unfold eps
  exact ite_eq_right (by decide)

theorem eps_2 : eps {2} = 1 := by
  unfold eps
  exact ite_eq_right (by decide)

theorem eps_3 : eps {3} = 1 := by
  unfold eps
  exact ite_eq_right (by decide)

theorem eps_01 : eps {0, 1} = -1 := by
  unfold eps
  exact ite_eq_left (by decide)

theorem eps_02 : eps {0, 2} = -1 := by
  unfold eps
  exact ite_eq_left (by decide)

theorem eps_03 : eps {0, 3} = -1 := by
  unfold eps
  exact ite_eq_left (by decide)

theorem eps_12 : eps {1, 2} = -1 := by
  unfold eps
  exact ite_eq_left (by decide)

theorem eps_13 : eps {1, 3} = -1 := by
  unfold eps
  exact ite_eq_left (by decide)

theorem eps_23 : eps {2, 3} = -1 := by
  unfold eps
  exact ite_eq_left (by decide)

theorem eps_012 : eps {0, 1, 2} = -1 := by
  unfold eps
  exact ite_eq_left (by decide)

theorem eps_013 : eps {0, 1, 3} = -1 := by
  unfold eps
  exact ite_eq_left (by decide)

theorem eps_023 : eps {0, 2, 3} = -1 := by
  unfold eps
  exact ite_eq_left (by decide)

theorem eps_123 : eps {1, 2, 3} = -1 := by
  unfold eps
  exact ite_eq_left (by decide)

theorem eps_0123 : eps {0, 1, 2, 3} = 1 := by
  unfold eps
  exact ite_eq_right (by decide)

/-- Normal ordering in a Clifford family `h : IsCliffordFamily E`. -/
macro "tc_simp" h:term : tactic =>
  `(tactic| simp only [cp_e, cp_0, cp_1, cp_2, cp_3, cp_01, cp_02, cp_03, cp_12, cp_13, cp_23, cp_012, cp_013, cp_023, cp_123, cp_0123,
    eps_e, eps_0, eps_1, eps_2, eps_3, eps_01, eps_02, eps_03, eps_12, eps_13, eps_23, eps_012, eps_013, eps_023, eps_123, eps_0123,
    cf_a10 $h, cf_a20 $h, cf_a30 $h, cf_a21 $h, cf_a31 $h, cf_a32 $h, cf_a10' $h, cf_a20' $h, cf_a30' $h, cf_a21' $h, cf_a31' $h, cf_a32' $h, cf_q0 $h, cf_q1 $h, cf_q2 $h, cf_q3 $h, cf_q0' $h, cf_q1' $h, cf_q2' $h, cf_q3' $h,
    mul_assoc, mul_neg, neg_mul, neg_neg, mul_one, one_mul,
    smul_mul_assoc, mul_smul_comm, smul_smul, smul_neg, neg_smul, one_smul, Complex.I_mul_I])

/-! ### Traces -/

theorem tr_one : (1 : Matrix (Fin 4) (Fin 4) ℂ).trace = 4 := by
  rw [Matrix.trace_one, Fintype.card_fin]
  norm_num

theorem trace_zero_of_anti {A K : Matrix (Fin 4) (Fin 4) ℂ} {η : ℂ} (hK : K * K = η • 1)
    (hη : η ≠ 0) (hanti : K * A = -(A * K)) : A.trace = 0 := by
  have h1 : (K * (K * A)).trace = η * A.trace := by
    rw [← mul_assoc, hK, smul_mul_assoc, one_mul, Matrix.trace_smul, smul_eq_mul]
  have h2 : (K * (K * A)).trace = -(η * A.trace) := by
    rw [hanti, mul_neg, Matrix.trace_neg, Matrix.trace_mul_comm, mul_assoc, hK, mul_smul_comm,
      mul_one, Matrix.trace_smul, smul_eq_mul]
  have e : η * A.trace = -(η * A.trace) := h1.symm.trans h2
  have h3 : η * A.trace = 0 := by linear_combination (1 / 2 : ℂ) * e
  exact (mul_eq_zero.mp h3).resolve_left hη

/-- 13 -/
theorem trace_cprod_aux {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E)
    {S : Finset (Fin 4)} (hS : S ≠ ∅) : (cprod E S).trace = 0 := by
  rcases finset_cases S with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  first
    | (refine trace_zero_of_anti (h.1 0) (eta_ne_zero 0) ?_; tc_simp h; done)
    | (refine trace_zero_of_anti (h.1 1) (eta_ne_zero 1) ?_; tc_simp h; done)
    | (refine trace_zero_of_anti (h.1 2) (eta_ne_zero 2) ?_; tc_simp h; done)
    | (refine trace_zero_of_anti (h.1 3) (eta_ne_zero 3) ?_; tc_simp h; done)
    | exact absurd rfl hS

set_option maxHeartbeats 4000000 in
-- 256 cases, each a short normal-ordering computation
theorem trace_mul_cprod {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E)
    (S T : Finset (Fin 4)) (hST : S ≠ T) : (cprod E S * cprod E T).trace = 0 := by
  rcases finset_cases S with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases finset_cases T with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  first
    | (refine trace_zero_of_anti (h.1 0) (eta_ne_zero 0) ?_; tc_simp h; done)
    | (refine trace_zero_of_anti (h.1 1) (eta_ne_zero 1) ?_; tc_simp h; done)
    | (refine trace_zero_of_anti (h.1 2) (eta_ne_zero 2) ?_; tc_simp h; done)
    | (refine trace_zero_of_anti (h.1 3) (eta_ne_zero 3) ?_; tc_simp h; done)
    | exact absurd rfl hST

theorem cprod_sq {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E)
    (S : Finset (Fin 4)) : cprod E S * cprod E S = 1 ∨ cprod E S * cprod E S = -1 := by
  rcases finset_cases S with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  first
    | (left; tc_simp h; done)
    | (right; tc_simp h; done)

/-- The sixteen products are linearly independent. -/
theorem cprod_indep {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E)
    (c : Finset (Fin 4) → ℂ) (hc : ∑ S, c S • cprod E S = 0) (S₀ : Finset (Fin 4)) :
    c S₀ = 0 := by
  have h1 : (cprod E S₀ * ∑ S, c S • cprod E S).trace = 0 := by
    rw [hc, mul_zero, Matrix.trace_zero]
  have h2 : (cprod E S₀ * ∑ S, c S • cprod E S).trace
      = ∑ S, c S * (cprod E S₀ * cprod E S).trace := by
    rw [Finset.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl (fun S _ => ?_)
    rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
  have h3 : ∑ S, c S * (cprod E S₀ * cprod E S).trace
      = c S₀ * (cprod E S₀ * cprod E S₀).trace :=
    Fintype.sum_eq_single S₀
      (fun S hS => by rw [trace_mul_cprod h S₀ S (Ne.symm hS), mul_zero])
  rw [h2, h3] at h1
  rcases mul_eq_zero.mp h1 with h4 | h4
  · exact h4
  · exfalso
    rcases cprod_sq h S₀ with e | e
    · rw [e, tr_one] at h4
      norm_num at h4
    · rw [e, Matrix.trace_neg, tr_one] at h4
      norm_num at h4

theorem card_eq_finrank :
    Fintype.card (Finset (Fin 4)) = Module.finrank ℂ (Matrix (Fin 4) (Fin 4) ℂ) := by
  first
    | (rw [Fintype.card_finset, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self]
       norm_num)
    | simp [Fintype.card_finset, Module.finrank_matrix]
    | norm_num [Fintype.card_finset, Module.finrank_matrix]

/-- 12 -/
theorem cprod_basis_aux {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E)
    (X : Matrix (Fin 4) (Fin 4) ℂ) :
    ∃! c : Finset (Fin 4) → ℂ, X = ∑ S, c S • cprod E S := by
  have hli : LinearIndependent ℂ (fun S : Finset (Fin 4) => cprod E S) :=
    Fintype.linearIndependent_iff.mpr (fun c hc S => cprod_indep h c hc S)
  have hspan := hli.span_eq_top_of_card_eq_finrank' card_eq_finrank
  have hX : X ∈ Submodule.span ℂ (Set.range fun S : Finset (Fin 4) => cprod E S) := by
    rw [hspan]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hX
  have hc2 : ∑ S, c S • cprod E S = X := hc
  refine ⟨c, hc2.symm, fun c' hc' => ?_⟩
  have hc3 : X = ∑ S, c' S • cprod E S := hc'
  funext S
  have h0 : ∑ S, (c' S - c S) • cprod E S = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [← hc3, hc2, sub_self]
  exact sub_eq_zero.mp (cprod_indep h _ h0 S)

/-! ### A joint eigenvector and the basis it generates -/

theorem sqv {M : Matrix (Fin 4) (Fin 4) ℂ} (hM : M * M = 1) (v : Fin 4 → ℂ) :
    M *ᵥ (M *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, hM, Matrix.one_mulVec]

theorem antiv {M N : Matrix (Fin 4) (Fin 4) ℂ} (hMN : M * N = -(N * M)) (v : Fin 4 → ℂ) :
    M *ᵥ (N *ᵥ v) = -(N *ᵥ (M *ᵥ v)) := by
  rw [Matrix.mulVec_mulVec, hMN, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec]

theorem joint_one {P R B L : Matrix (Fin 4) (Fin 4) ℂ}
    (hPP : P * P = 1) (hRR : R * R = 1) (hPR : P * R = R * P)
    (hBB : B * B = 1) (hLL : L * L = 1)
    (hPB : P * B = -(B * P)) (hRB : R * B = B * R)
    (hPL : P * L = L * P) (hRL : R * L = -(L * R)) :
    ∃ w : Fin 4 → ℂ, w ≠ 0 ∧ P *ᵥ w = (1 : ℂ) • w ∧ R *ᵥ w = (1 : ℂ) • w := by
  have hv : (fun _ : Fin 4 => (1 : ℂ)) ≠ 0 := fun hh => by
    simpa using congrFun hh (0 : Fin 4)
  obtain ⟨a, ha, w₁, hw₁0, hPw₁, -⟩ := refine_eig hPP hv
  obtain ⟨b, hb, w, hw0, hRw, hpres⟩ := refine_eig hRR hw₁0
  have hPw : P *ᵥ w = a • w := hpres P hPR a hPw₁
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact ⟨w, hw0, hPw, hRw⟩
  · refine ⟨L *ᵥ w, mulVec_ne_zero_of_sq hLL hw0, comm_eig hPL hPw, ?_⟩
    have h1 := anti_eig hRL hRw
    rwa [neg_neg] at h1
  · refine ⟨B *ᵥ w, mulVec_ne_zero_of_sq hBB hw0, ?_, comm_eig hRB hRw⟩
    have h1 := anti_eig hPB hPw
    rwa [neg_neg] at h1
  · refine ⟨B *ᵥ (L *ᵥ w), mulVec_ne_zero_of_sq hBB (mulVec_ne_zero_of_sq hLL hw0), ?_, ?_⟩
    · have h1 := anti_eig hPB (comm_eig hPL hPw)
      rwa [neg_neg] at h1
    · have h1 := comm_eig hRB (anti_eig hRL hRw)
      rwa [neg_neg] at h1

theorem joint_basis {P R B L : Matrix (Fin 4) (Fin 4) ℂ}
    (hPP : P * P = 1) (hRR : R * R = 1) (hPR : P * R = R * P)
    (hBB : B * B = 1) (hLL : L * L = 1)
    (hPB : P * B = -(B * P)) (hRB : R * B = B * R)
    (hPL : P * L = L * P) (hRL : R * L = -(L * R)) :
    ∃ w : Fin 4 → ℂ, P *ᵥ w = w ∧ R *ᵥ w = w ∧
      LinearIndependent ℂ ![w, B *ᵥ w, L *ᵥ w, B *ᵥ (L *ᵥ w)] := by
  obtain ⟨w, hw0, hPw, hRw⟩ := joint_one hPP hRR hPR hBB hLL hPB hRB hPL hRL
  have hA1 : P *ᵥ (B *ᵥ w) = (-1 : ℂ) • (B *ᵥ w) := anti_eig hPB hPw
  have hK1 : R *ᵥ (B *ᵥ w) = (1 : ℂ) • (B *ᵥ w) := comm_eig hRB hRw
  have hA2 : P *ᵥ (L *ᵥ w) = (1 : ℂ) • (L *ᵥ w) := comm_eig hPL hPw
  have hK2 : R *ᵥ (L *ᵥ w) = (-1 : ℂ) • (L *ᵥ w) := anti_eig hRL hRw
  have hA3 : P *ᵥ (B *ᵥ (L *ᵥ w)) = (-1 : ℂ) • (B *ᵥ (L *ᵥ w)) := anti_eig hPB hA2
  have hK3 : R *ᵥ (B *ᵥ (L *ᵥ w)) = (-1 : ℂ) • (B *ᵥ (L *ᵥ w)) := comm_eig hRB hK2
  have n1 : B *ᵥ w ≠ 0 := mulVec_ne_zero_of_sq hBB hw0
  have n2 : L *ᵥ w ≠ 0 := mulVec_ne_zero_of_sq hLL hw0
  have n3 : B *ᵥ (L *ᵥ w) ≠ 0 := mulVec_ne_zero_of_sq hBB n2
  have hT : ∀ (u : Fin 4 → ℂ) (s t : ℂ), P *ᵥ u = s • u → R *ᵥ u = t • u →
      Matrix.toLin' (P + (2 : ℂ) • R) u = (s + 2 * t) • u := by
    intro u s t h1 h2
    rw [Matrix.toLin'_apply, Matrix.add_mulVec, Matrix.smul_mulVec, h1, h2, smul_smul,
      ← add_smul]
  have hli : LinearIndependent ℂ ![w, B *ᵥ w, L *ᵥ w, B *ᵥ (L *ᵥ w)] := by
    refine Module.End.eigenvectors_linearIndependent' (Matrix.toLin' (P + (2 : ℂ) • R))
      ![(1 : ℂ) + 2 * 1, -1 + 2 * 1, 1 + 2 * -1, -1 + 2 * -1]
      (ev_inj (Or.inl rfl) (Or.inl rfl)) _ ?_
    intro i
    fin_cases i
    · exact Module.End.hasEigenvector_iff.mpr
        ⟨Module.End.mem_eigenspace_iff.mpr (hT _ _ _ hPw hRw), hw0⟩
    · exact Module.End.hasEigenvector_iff.mpr
        ⟨Module.End.mem_eigenspace_iff.mpr (hT _ _ _ hA1 hK1), n1⟩
    · exact Module.End.hasEigenvector_iff.mpr
        ⟨Module.End.mem_eigenspace_iff.mpr (hT _ _ _ hA2 hK2), n2⟩
    · exact Module.End.hasEigenvector_iff.mpr
        ⟨Module.End.mem_eigenspace_iff.mpr (hT _ _ _ hA3 hK3), n3⟩
  exact ⟨w, by rw [hPw, one_smul], by rw [hRw, one_smul], hli⟩

/-! ### The standard family and the normal form -/

def stdM0 : Matrix (Fin 4) (Fin 4) ℂ := !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0]

def stdM1 : Matrix (Fin 4) (Fin 4) ℂ := !![0, I, 0, 0; -I, 0, 0, 0; 0, 0, 0, I; 0, 0, -I, 0]

def stdM2 : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, -1, 0, 0]

def stdM3 : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, -1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, -1, 0, 0]

/-- The standard family: the matrices of any Clifford family in the basis of `joint_basis`. -/
def stdM : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ := ![stdM0, stdM1, stdM2, stdM3]

theorem stdM_0 : stdM 0 = stdM0 := rfl
theorem stdM_1 : stdM 1 = stdM1 := rfl
theorem stdM_2 : stdM 2 = stdM2 := rfl
theorem stdM_3 : stdM 3 = stdM3 := rfl

/-- A matrix acts on the columns of `(Matrix.of u)ᵀ`. -/
theorem mul_cols (A N : Matrix (Fin 4) (Fin 4) ℂ) (u : Fin 4 → Fin 4 → ℂ)
    (hcol : ∀ c, A *ᵥ u c = ∑ k, N k c • u k) :
    A * (Matrix.of u)ᵀ = (Matrix.of u)ᵀ * N := by
  ext r c
  calc (A * (Matrix.of u)ᵀ) r c = (A *ᵥ u c) r := rfl
    _ = (∑ k, N k c • u k) r := congrFun (hcol c) r
    _ = ∑ k, (N k c • u k) r := by rw [Finset.sum_apply]
    _ = ∑ k, (Matrix.of u)ᵀ r k * N k c :=
        Finset.sum_congr rfl (fun k _ => show N k c * u k r = u k r * N k c from mul_comm _ _)
    _ = ((Matrix.of u)ᵀ * N) r c := rfl

theorem std_col0 {A : Matrix (Fin 4) (Fin 4) ℂ} {u0 u1 u2 u3 : Fin 4 → ℂ}
    (h0 : A *ᵥ u0 = u1) (h1 : A *ᵥ u1 = u0) (h2 : A *ᵥ u2 = u3) (h3 : A *ᵥ u3 = u2) :
    A * (Matrix.of ![u0, u1, u2, u3])ᵀ = (Matrix.of ![u0, u1, u2, u3])ᵀ * stdM0 := by
  refine mul_cols _ _ _ (fun c => ?_)
  fin_cases c <;> simp [Fin.sum_univ_four, stdM0, h0, h1, h2, h3]

theorem std_col1 {A : Matrix (Fin 4) (Fin 4) ℂ} {u0 u1 u2 u3 : Fin 4 → ℂ}
    (h0 : A *ᵥ u0 = (-I) • u1) (h1 : A *ᵥ u1 = I • u0) (h2 : A *ᵥ u2 = (-I) • u3)
    (h3 : A *ᵥ u3 = I • u2) :
    A * (Matrix.of ![u0, u1, u2, u3])ᵀ = (Matrix.of ![u0, u1, u2, u3])ᵀ * stdM1 := by
  refine mul_cols _ _ _ (fun c => ?_)
  fin_cases c <;> simp [Fin.sum_univ_four, stdM1, h0, h1, h2, h3]

theorem std_col2 {A : Matrix (Fin 4) (Fin 4) ℂ} {u0 u1 u2 u3 : Fin 4 → ℂ}
    (h0 : A *ᵥ u0 = u2) (h1 : A *ᵥ u1 = -u3) (h2 : A *ᵥ u2 = u0) (h3 : A *ᵥ u3 = -u1) :
    A * (Matrix.of ![u0, u1, u2, u3])ᵀ = (Matrix.of ![u0, u1, u2, u3])ᵀ * stdM2 := by
  refine mul_cols _ _ _ (fun c => ?_)
  fin_cases c <;> simp [Fin.sum_univ_four, stdM2, h0, h1, h2, h3]

theorem std_col3 {A : Matrix (Fin 4) (Fin 4) ℂ} {u0 u1 u2 u3 : Fin 4 → ℂ}
    (h0 : A *ᵥ u0 = u2) (h1 : A *ᵥ u1 = -u3) (h2 : A *ᵥ u2 = -u0) (h3 : A *ᵥ u3 = u1) :
    A * (Matrix.of ![u0, u1, u2, u3])ᵀ = (Matrix.of ![u0, u1, u2, u3])ᵀ * stdM3 := by
  refine mul_cols _ _ _ (fun c => ?_)
  fin_cases c <;> simp [Fin.sum_univ_four, stdM3, h0, h1, h2, h3]

/-- Every Clifford family is conjugate to the standard family. -/
theorem normal_form {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E) :
    ∃ T : Matrix (Fin 4) (Fin 4) ℂ, IsUnit T.det ∧ ∀ i, E i * T = T * stdM i := by
  have hPP : (I • (E 0 * E 1)) * (I • (E 0 * E 1)) = 1 := by tc_simp h
  have hRR : (E 2 * E 3) * (E 2 * E 3) = 1 := by tc_simp h
  have hPR : (I • (E 0 * E 1)) * (E 2 * E 3) = (E 2 * E 3) * (I • (E 0 * E 1)) := by tc_simp h
  have hPB : (I • (E 0 * E 1)) * E 0 = -(E 0 * (I • (E 0 * E 1))) := by tc_simp h
  have hRB : (E 2 * E 3) * E 0 = E 0 * (E 2 * E 3) := by tc_simp h
  have hPL : (I • (E 0 * E 1)) * E 2 = E 2 * (I • (E 0 * E 1)) := by tc_simp h
  have hRL : (E 2 * E 3) * E 2 = -(E 2 * (E 2 * E 3)) := by tc_simp h
  obtain ⟨w, hPw, hRw, hli⟩ :=
    joint_basis hPP hRR hPR (cf_q0 h) (cf_q2 h) hPB hRB hPL hRL
  have m1 : E 0 * (I • (E 0 * E 1)) = I • E 1 := by tc_simp h
  have e1 : E 0 *ᵥ w = I • (E 1 *ᵥ w) := by
    calc E 0 *ᵥ w = E 0 *ᵥ ((I • (E 0 * E 1)) *ᵥ w) := by rw [hPw]
      _ = (E 0 * (I • (E 0 * E 1))) *ᵥ w := by rw [Matrix.mulVec_mulVec]
      _ = I • (E 1 *ᵥ w) := by rw [m1, Matrix.smul_mulVec]
  have f1 : E 1 *ᵥ w = (-I) • (E 0 *ᵥ w) := by
    rw [e1, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  have f3 : E 3 *ᵥ w = E 2 *ᵥ w := by
    calc E 3 *ᵥ w = (E 2 * (E 2 * E 3)) *ᵥ w := by rw [cf_q2' h]
      _ = E 2 *ᵥ ((E 2 * E 3) *ᵥ w) := by rw [Matrix.mulVec_mulVec]
      _ = E 2 *ᵥ w := by rw [hRw]
  -- the action of `E 1` on the basis
  have g11 : E 1 *ᵥ (E 0 *ᵥ w) = I • w := by
    rw [antiv (cf_a10 h), f1, Matrix.mulVec_smul, sqv (cf_q0 h), neg_smul, neg_neg]
  have g12 : E 1 *ᵥ (E 2 *ᵥ w) = (-I) • (E 0 *ᵥ (E 2 *ᵥ w)) := by
    rw [antiv (cf_anti h (show (1 : Fin 4) ≠ 2 by decide)), f1, Matrix.mulVec_smul,
      antiv (cf_a20 h), smul_neg, neg_neg]
  have g13 : E 1 *ᵥ (E 0 *ᵥ (E 2 *ᵥ w)) = I • (E 2 *ᵥ w) := by
    rw [antiv (cf_a10 h), g12, Matrix.mulVec_smul, sqv (cf_q0 h), neg_smul, neg_neg]
  -- the action of `E 2`
  have g21 : E 2 *ᵥ (E 0 *ᵥ w) = -(E 0 *ᵥ (E 2 *ᵥ w)) := antiv (cf_a20 h) w
  have g23 : E 2 *ᵥ (E 0 *ᵥ (E 2 *ᵥ w)) = -(E 0 *ᵥ w) := by
    rw [antiv (cf_a20 h), sqv (cf_q2 h)]
  -- the action of `E 3`
  have g31 : E 3 *ᵥ (E 0 *ᵥ w) = -(E 0 *ᵥ (E 2 *ᵥ w)) := by
    rw [antiv (cf_a30 h), f3]
  have g32 : E 3 *ᵥ (E 2 *ᵥ w) = -w := by
    rw [antiv (cf_a32 h), f3, sqv (cf_q2 h)]
  have g33 : E 3 *ᵥ (E 0 *ᵥ (E 2 *ᵥ w)) = E 0 *ᵥ w := by
    rw [antiv (cf_a30 h), g32, Matrix.mulVec_neg, neg_neg]
  have hunit : IsUnit (Matrix.of ![w, E 0 *ᵥ w, E 2 *ᵥ w, E 0 *ᵥ (E 2 *ᵥ w)])ᵀ :=
    Matrix.linearIndependent_cols_iff_isUnit.mp hli
  refine ⟨(Matrix.of ![w, E 0 *ᵥ w, E 2 *ᵥ w, E 0 *ᵥ (E 2 *ᵥ w)])ᵀ,
    (Matrix.isUnit_iff_isUnit_det _).mp hunit, fun i => ?_⟩
  rcases fin4_cases i with rfl | rfl | rfl | rfl
  · rw [stdM_0]
    exact std_col0 rfl (sqv (cf_q0 h) _) rfl (sqv (cf_q0 h) _)
  · rw [stdM_1]
    exact std_col1 f1 g11 g12 g13
  · rw [stdM_2]
    exact std_col2 rfl g21 (sqv (cf_q2 h) _) g23
  · rw [stdM_3]
    exact std_col3 f3 g31 g32 g33

/-- 14 -/
theorem pauli_aux {E E' : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E)
    (h' : IsCliffordFamily E') :
    ∃ S : Matrix (Fin 4) (Fin 4) ℂ, S.det ≠ 0 ∧ ∀ i, E' i * S = S * E i := by
  obtain ⟨T, hT, hTE⟩ := normal_form h
  obtain ⟨T', hT', hTE'⟩ := normal_form h'
  have hTi : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv T hT
  have hiT : T⁻¹ * T = 1 := Matrix.nonsing_inv_mul T hT
  have key : ∀ i, T⁻¹ * E i = stdM i * T⁻¹ := by
    intro i
    calc T⁻¹ * E i = T⁻¹ * E i * (T * T⁻¹) := by rw [hTi, mul_one]
      _ = T⁻¹ * (E i * T) * T⁻¹ := by simp only [mul_assoc]
      _ = T⁻¹ * (T * stdM i) * T⁻¹ := by rw [hTE i]
      _ = T⁻¹ * T * stdM i * T⁻¹ := by simp only [mul_assoc]
      _ = stdM i * T⁻¹ := by rw [hiT, one_mul]
  have hdi : (T⁻¹).det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hiT
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  refine ⟨T' * T⁻¹, ?_, fun i => ?_⟩
  · rw [Matrix.det_mul]
    exact mul_ne_zero hT'.ne_zero hdi
  · calc E' i * (T' * T⁻¹) = E' i * T' * T⁻¹ := by simp only [mul_assoc]
      _ = T' * stdM i * T⁻¹ := by rw [hTE' i]
      _ = T' * (stdM i * T⁻¹) := by simp only [mul_assoc]
      _ = T' * (T⁻¹ * E i) := by rw [key i]
      _ = T' * T⁻¹ * E i := by simp only [mul_assoc]

/-! ### Self-adjointness as rewrite rules -/

theorem cf_sa {G : Matrix (Fin 4) (Fin 4) ℂ} {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFor G E) (i : Fin 4) :
    (E i)ᴴ * G = G * E i := h.1 i

theorem cf_sa' {G : Matrix (Fin 4) (Fin 4) ℂ} {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFor G E) (i : Fin 4)
    (z : Matrix (Fin 4) (Fin 4) ℂ) : (E i)ᴴ * (G * z) = G * (E i * z) := by
  rw [← mul_assoc, cf_sa h i, mul_assoc]

/-- Normal ordering with adjoints moved through the form: `h : IsCliffordFor G E`,
`hf : IsCliffordFamily E`. -/
macro "tca_simp" h:term:max hf:term:max : tactic =>
  `(tactic| simp only [cp_e, cp_0, cp_1, cp_2, cp_3, cp_01, cp_02, cp_03, cp_12, cp_13, cp_23, cp_012, cp_013, cp_023, cp_123, cp_0123,
    eps_e, eps_0, eps_1, eps_2, eps_3, eps_01, eps_02, eps_03, eps_12, eps_13, eps_23, eps_012, eps_013, eps_023, eps_123, eps_0123,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_one, cf_sa $h, cf_sa' $h,
    cf_a10 $hf, cf_a20 $hf, cf_a30 $hf, cf_a21 $hf, cf_a31 $hf, cf_a32 $hf, cf_a10' $hf, cf_a20' $hf, cf_a30' $hf, cf_a21' $hf, cf_a31' $hf, cf_a32' $hf, cf_q0 $hf, cf_q1 $hf, cf_q2 $hf, cf_q3 $hf, cf_q0' $hf, cf_q1' $hf, cf_q2' $hf, cf_q3' $hf,
    mul_assoc, mul_neg, neg_mul, neg_neg, mul_one, one_mul,
    smul_mul_assoc, mul_smul_comm, smul_smul, smul_neg, neg_smul, one_smul, Complex.I_mul_I])

end

end TwistedClifford
