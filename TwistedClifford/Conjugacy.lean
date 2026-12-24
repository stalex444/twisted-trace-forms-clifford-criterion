module

public import Mathlib
public import TwistedClifford.Basis

@[expose] public section

/-!
# The ten are closed under the commutator; Clifford sets of one form

* `ten_gen`, `ten_bracket_aux` (statement 19): the commutator of two of the ten products of two
  or three members is `0` or `±2` times one of the ten (100 pairs), and the commutator is
  bilinear.
* `omega_sq`, `omega_anti`, `omega_adj`: the fourfold product squares to `-1`, anticommutes with
  each member, and is self-adjoint for a form for which the members are.
* `unitary_stabilizer_aux` (statement 22, here for a Clifford set): a matrix commuting with the
  members is a scalar `c`, and preserving `G ≠ 0` forces `star c * c = 1`.
* `clifford_not_conj_neg_aux` (statement 21): if `E i * U = -(U * E i)` for every `i`, then
  `omega E * U` commutes with the members, so `U = -(c • omega E)` for a scalar `c`. Then
  `Uᴴ * G * U = -(normSq c • G)`, which is not `G`.
* `clifford_conj_unitary_aux` (statement 20, here for a nonzero Hermitian `G`): by `pauli_aux`
  there is an invertible `S` with `E' i * S = S * E i`. The form `Sᴴ * G * S` is Hermitian and
  the `E i` are self-adjoint for it, so it is `c • G` with `c` real and nonzero
  (`form_unique_of_ne_zero`). For `c > 0` a real multiple of `S` preserves `G`. For `c < 0` a
  real multiple of `S * omega E` does, and it satisfies `E' i * U = -(U * E i)`.

The compared forms of statements 20 and 22 are `clifford_conj_unitary_aux'` and
`unitary_stabilizer_of_family` in `ControlsExt.lean`.
-/

namespace TwistedClifford

open Matrix Complex

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

noncomputable section

/-! ### The ten products of two or three members close under the bracket -/

theorem two_three_cases (S : Finset (Fin 4)) (hS : S.card = 2 ∨ S.card = 3) :
    S = {0, 1} ∨ S = {0, 2} ∨ S = {0, 3} ∨ S = {1, 2} ∨ S = {1, 3} ∨ S = {2, 3} ∨
      S = {0, 1, 2} ∨ S = {0, 1, 3} ∨ S = {0, 2, 3} ∨ S = {1, 2, 3} := by
  rcases finset_cases S with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  first
    | (exfalso; revert hS; decide)
    | simp

theorem ten_gen_mem (E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) {S : Finset (Fin 4)}
    (hS : S.card = 2 ∨ S.card = 3) : cprod E S ∈ ten E :=
  Submodule.subset_span ⟨S, hS, rfl⟩

theorem ten_br_zero {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} {X Y : Matrix (Fin 4) (Fin 4) ℂ}
    (e : X * Y = Y * X) : X * Y - Y * X ∈ ten E := by
  rw [e, sub_self]
  exact Submodule.zero_mem _

theorem ten_br_pos {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} {X Y : Matrix (Fin 4) (Fin 4) ℂ}
    (C : Finset (Fin 4)) (hC : C.card = 2 ∨ C.card = 3) (e1 : X * Y = cprod E C)
    (e2 : Y * X = -cprod E C) : X * Y - Y * X ∈ ten E := by
  have e3 : X * Y - Y * X = (2 : ℝ) • cprod E C := by
    rw [e1, e2, sub_neg_eq_add, two_smul]
  rw [e3]
  exact Submodule.smul_mem _ _ (ten_gen_mem E hC)

theorem ten_br_neg {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} {X Y : Matrix (Fin 4) (Fin 4) ℂ}
    (C : Finset (Fin 4)) (hC : C.card = 2 ∨ C.card = 3) (e1 : X * Y = -cprod E C)
    (e2 : Y * X = cprod E C) : X * Y - Y * X ∈ ten E := by
  have e3 : X * Y - Y * X = (-2 : ℝ) • cprod E C := by
    rw [e1, e2, neg_smul, two_smul]
    abel
  rw [e3]
  exact Submodule.smul_mem _ _ (ten_gen_mem E hC)

set_option maxHeartbeats 4000000 in
-- 100 pairs of generators, each a short normal-ordering computation
theorem ten_gen {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E)
    (A B : Finset (Fin 4)) (hA : A.card = 2 ∨ A.card = 3) (hB : B.card = 2 ∨ B.card = 3) :
    cprod E A * cprod E B - cprod E B * cprod E A ∈ ten E := by
  rcases two_three_cases A hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases two_three_cases B hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ten_br_zero (by tc_simp h)
  · exact ten_br_neg {1, 2} (by decide) (by tc_simp h) (by tc_simp h)
  · exact ten_br_neg {1, 3} (by decide) (by tc_simp h) (by tc_simp h)
  · exact ten_br_pos {0, 2} (by decide) (by tc_simp h) (by tc_simp h)
  · exact ten_br_pos {0, 3} (by decide) (by tc_simp h) (by tc_simp h)
  · exact ten_br_zero (by tc_simp h)
  · exact ten_br_zero (by tc_simp h)
  · exact ten_br_zero (by tc_simp h)
  · exact ten_br_neg {1, 2, 3} (by decide) (by tc_simp h) (by tc_simp h)
  · exact ten_br_pos {0, 2, 3} (by decide) (by tc_simp h) (by tc_simp h)
  · exact ten_br_pos {1, 2} (by decide) (by tc_simp h) (by tc_simp h)
  · exact ten_br_zero (by tc_simp h)
  · exact ten_br_neg {2, 3} (by decide) (by tc_simp h) (by tc_simp h)
  · exact ten_br_neg {0, 1} (by decide) (by tc_simp h) (by tc_simp h)
  · exact ten_br_zero (by tc_simp h)
  · exact ten_br_pos {0, 3} (by decide) (by tc_simp h) (by tc_simp h)
  · exact ten_br_zero (by tc_simp h)
  · exact ten_br_pos {1, 2, 3} (by decide) (by tc_simp h) (by tc_simp h)
  · exact ten_br_zero (by tc_simp h)
  · exact ten_br_neg {0, 1, 3} (by decide) (by tc_simp h) (by tc_simp h)
  · exact ten_br_pos {1, 3} (by decide) (by tc_simp h) (by tc_simp h)
  · exact ten_br_pos {2, 3} (by decide) (by tc_simp h) (by tc_simp h)
  · exact ten_br_zero (by tc_simp h)
  · exact ten_br_zero (by tc_simp h)
  · exact ten_br_pos {0, 1} (by decide) (by tc_simp h) (by tc_simp h)
  · exact ten_br_pos {0, 2} (by decide) (by tc_simp h) (by tc_simp h)
  · exact ten_br_neg {1, 2, 3} (by decide) (by tc_simp h) (by tc_simp h)
  · exact ten_br_zero (by tc_simp h)
  · exact ten_br_zero (by tc_simp h)
  · exact ten_br_neg {0, 1, 2} (by decide) (by tc_simp h) (by tc_simp h)
  · exact ten_br_neg {0, 2} (by decide) (by tc_simp h) (by tc_simp h)
  · exact ten_br_pos {0, 1} (by decide) (by tc_simp h) (by tc_simp h)
  · exact ten_br_zero (by tc_simp h)
  · exact ten_br_zero (by tc_simp h)
  · exact ten_br_neg {2, 3} (by decide) (by tc_simp h) (by tc_simp h)
  · exact ten_br_pos {1, 3} (by decide) (by tc_simp h) (by tc_simp h)
  · exact ten_br_zero (by tc_simp h)
  · exact ten_br_neg {0, 2, 3} (by decide) (by tc_simp h) (by tc_simp h)
  · exact ten_br_pos {0, 1, 3} (by decide) (by tc_simp h) (by tc_simp h)
  · exact ten_br_zero (by tc_simp h)
  · exact ten_br_neg {0, 3} (by decide) (by tc_simp h) (by tc_simp h)
  · exact ten_br_zero (by tc_simp h)
  · exact ten_br_neg {0, 1} (by decide) (by tc_simp h) (by tc_simp h)
  · exact ten_br_pos {2, 3} (by decide) (by tc_simp h) (by tc_simp h)
  · exact ten_br_zero (by tc_simp h)
  · exact ten_br_pos {1, 2} (by decide) (by tc_simp h) (by tc_simp h)
  · exact ten_br_pos {0, 2, 3} (by decide) (by tc_simp h) (by tc_simp h)
  · exact ten_br_zero (by tc_simp h)
  · exact ten_br_pos {0, 1, 2} (by decide) (by tc_simp h) (by tc_simp h)
  · exact ten_br_zero (by tc_simp h)
  · exact ten_br_zero (by tc_simp h)
  · exact ten_br_neg {0, 3} (by decide) (by tc_simp h) (by tc_simp h)
  · exact ten_br_neg {0, 2} (by decide) (by tc_simp h) (by tc_simp h)
  · exact ten_br_neg {1, 3} (by decide) (by tc_simp h) (by tc_simp h)
  · exact ten_br_neg {1, 2} (by decide) (by tc_simp h) (by tc_simp h)
  · exact ten_br_zero (by tc_simp h)
  · exact ten_br_neg {0, 1, 3} (by decide) (by tc_simp h) (by tc_simp h)
  · exact ten_br_neg {0, 1, 2} (by decide) (by tc_simp h) (by tc_simp h)
  · exact ten_br_zero (by tc_simp h)
  · exact ten_br_zero (by tc_simp h)
  · exact ten_br_zero (by tc_simp h)
  · exact ten_br_zero (by tc_simp h)
  · exact ten_br_pos {1, 2, 3} (by decide) (by tc_simp h) (by tc_simp h)
  · exact ten_br_zero (by tc_simp h)
  · exact ten_br_neg {0, 2, 3} (by decide) (by tc_simp h) (by tc_simp h)
  · exact ten_br_pos {0, 1, 3} (by decide) (by tc_simp h) (by tc_simp h)
  · exact ten_br_zero (by tc_simp h)
  · exact ten_br_neg {2, 3} (by decide) (by tc_simp h) (by tc_simp h)
  · exact ten_br_pos {1, 3} (by decide) (by tc_simp h) (by tc_simp h)
  · exact ten_br_neg {0, 3} (by decide) (by tc_simp h) (by tc_simp h)
  · exact ten_br_zero (by tc_simp h)
  · exact ten_br_neg {1, 2, 3} (by decide) (by tc_simp h) (by tc_simp h)
  · exact ten_br_zero (by tc_simp h)
  · exact ten_br_pos {0, 2, 3} (by decide) (by tc_simp h) (by tc_simp h)
  · exact ten_br_zero (by tc_simp h)
  · exact ten_br_pos {0, 1, 2} (by decide) (by tc_simp h) (by tc_simp h)
  · exact ten_br_pos {2, 3} (by decide) (by tc_simp h) (by tc_simp h)
  · exact ten_br_zero (by tc_simp h)
  · exact ten_br_pos {1, 2} (by decide) (by tc_simp h) (by tc_simp h)
  · exact ten_br_neg {0, 2} (by decide) (by tc_simp h) (by tc_simp h)
  · exact ten_br_pos {1, 2, 3} (by decide) (by tc_simp h) (by tc_simp h)
  · exact ten_br_zero (by tc_simp h)
  · exact ten_br_zero (by tc_simp h)
  · exact ten_br_neg {0, 1, 3} (by decide) (by tc_simp h) (by tc_simp h)
  · exact ten_br_neg {0, 1, 2} (by decide) (by tc_simp h) (by tc_simp h)
  · exact ten_br_zero (by tc_simp h)
  · exact ten_br_neg {1, 3} (by decide) (by tc_simp h) (by tc_simp h)
  · exact ten_br_neg {1, 2} (by decide) (by tc_simp h) (by tc_simp h)
  · exact ten_br_zero (by tc_simp h)
  · exact ten_br_pos {0, 1} (by decide) (by tc_simp h) (by tc_simp h)
  · exact ten_br_neg {0, 2, 3} (by decide) (by tc_simp h) (by tc_simp h)
  · exact ten_br_pos {0, 1, 3} (by decide) (by tc_simp h) (by tc_simp h)
  · exact ten_br_pos {0, 1, 2} (by decide) (by tc_simp h) (by tc_simp h)
  · exact ten_br_zero (by tc_simp h)
  · exact ten_br_zero (by tc_simp h)
  · exact ten_br_zero (by tc_simp h)
  · exact ten_br_pos {0, 3} (by decide) (by tc_simp h) (by tc_simp h)
  · exact ten_br_pos {0, 2} (by decide) (by tc_simp h) (by tc_simp h)
  · exact ten_br_neg {0, 1} (by decide) (by tc_simp h) (by tc_simp h)
  · exact ten_br_zero (by tc_simp h)

/-- 19 -/
theorem ten_bracket_aux {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E)
    {X Y : Matrix (Fin 4) (Fin 4) ℂ} (hX : X ∈ ten E) (hY : Y ∈ ten E) :
    X * Y - Y * X ∈ ten E := by
  refine Submodule.span_induction₂ (p := fun x y _ _ => x * y - y * x ∈ ten E)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hX hY
  · rintro x y ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    exact ten_gen h A B hA hB
  · intro y _
    show 0 * y - y * 0 ∈ ten E
    rw [zero_mul, mul_zero, sub_self]
    exact Submodule.zero_mem _
  · intro x _
    show x * 0 - 0 * x ∈ ten E
    rw [zero_mul, mul_zero, sub_self]
    exact Submodule.zero_mem _
  · intro x y z _ _ _ h1 h2
    show (x + y) * z - z * (x + y) ∈ ten E
    have e : (x + y) * z - z * (x + y) = (x * z - z * x) + (y * z - z * y) := by
      rw [add_mul, mul_add]
      abel
    rw [e]
    exact Submodule.add_mem _ h1 h2
  · intro x y z _ _ _ h1 h2
    show x * (y + z) - (y + z) * x ∈ ten E
    have e : x * (y + z) - (y + z) * x = (x * y - y * x) + (x * z - z * x) := by
      rw [add_mul, mul_add]
      abel
    rw [e]
    exact Submodule.add_mem _ h1 h2
  · intro r x y _ _ h1
    show (r • x) * y - y * (r • x) ∈ ten E
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]
    exact Submodule.smul_mem _ r h1
  · intro r x y _ _ h1
    show x * (r • y) - (r • y) * x ∈ ten E
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]
    exact Submodule.smul_mem _ r h1

/-! ### Congruences by scalars, and the fourfold product -/

theorem neg_congr (V G : Matrix (Fin 4) (Fin 4) ℂ) : (-V)ᴴ * G * (-V) = Vᴴ * G * V := by
  rw [Matrix.conjTranspose_neg, neg_mul, neg_mul, mul_neg, neg_neg]

theorem smul_congr (c : ℂ) (V G : Matrix (Fin 4) (Fin 4) ℂ) :
    (c • V)ᴴ * G * (c • V) = (star c * c) • (Vᴴ * G * V) := by
  rw [Matrix.conjTranspose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul]

theorem star_mul_self_eq (c : ℂ) : star c * c = ((Complex.normSq c : ℝ) : ℂ) :=
  Complex.normSq_eq_conj_mul_self.symm

theorem omega_sq {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E) :
    omega E * omega E = -1 := by
  unfold omega
  tc_simp h

theorem omega_anti {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E) (i : Fin 4) :
    E i * omega E = -(omega E * E i) := by
  unfold omega
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;> tc_simp h

theorem omega_adj {G : Matrix (Fin 4) (Fin 4) ℂ} {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    (h : IsCliffordFor G E) : (omega E)ᴴ * G = G * omega E := by
  have hf : IsCliffordFamily E := h.2
  unfold omega
  tca_simp h hf

/-- 22 -/
theorem unitary_stabilizer_aux {G : Matrix (Fin 4) (Fin 4) ℂ} {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    (hne : G ≠ 0) (h : IsCliffordFor G E) {U : Matrix (Fin 4) (Fin 4) ℂ} (hU : IsUnitaryFor G U)
    (hc : ∀ i, E i * U = U * E i) : ∃ c : ℂ, ‖c‖ = 1 ∧ U = c • 1 := by
  obtain ⟨c, hUc⟩ := commutant_scalar_aux h.2.1 h.2.2 (fun i => (hc i).symm)
  have hU' : Uᴴ * G * U = G := hU
  rw [hUc, smul_congr, Matrix.conjTranspose_one, one_mul, mul_one, star_mul_self_eq] at hU'
  have h1 : ((Complex.normSq c : ℝ) : ℂ) = 1 := by
    have h2 : (((Complex.normSq c : ℝ) : ℂ) - 1) • G = 0 := by
      rw [sub_smul, one_smul, hU', sub_self]
    rcases smul_eq_zero.mp h2 with h3 | h3
    · exact sub_eq_zero.mp h3
    · exact absurd h3 hne
  have h4 : Complex.normSq c = 1 := by exact_mod_cast h1
  refine ⟨c, ?_, hUc⟩
  have h5 : ‖c‖ * ‖c‖ = 1 := by rw [Complex.norm_mul_self_eq_normSq, h4]
  rcases mul_self_eq_one_iff.mp h5 with h6 | h6
  · exact h6
  · exfalso
    have h7 := norm_nonneg c
    linarith

/-- 21 -/
theorem clifford_not_conj_neg_aux {G : Matrix (Fin 4) (Fin 4) ℂ}
    {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (hne : G ≠ 0) (h : IsCliffordFor G E) :
    ¬ ∃ U : Matrix (Fin 4) (Fin 4) ℂ, IsUnitaryFor G U ∧ ∀ i, E i * U = -(U * E i) := by
  rintro ⟨U, hU, hUE⟩
  have hf : IsCliffordFamily E := h.2
  have hωω : omega E * omega E = -1 := omega_sq hf
  have hω' : ∀ i, omega E * E i = -(E i * omega E) := fun i => by
    rw [omega_anti hf i, neg_neg]
  have hUE' : ∀ i, U * E i = -(E i * U) := fun i => by rw [hUE i, neg_neg]
  have hcomm : ∀ i, (omega E * U) * E i = E i * (omega E * U) := by
    intro i
    calc omega E * U * E i = omega E * (U * E i) := mul_assoc _ _ _
      _ = omega E * -(E i * U) := by rw [hUE' i]
      _ = -(omega E * E i * U) := by rw [mul_neg, mul_assoc]
      _ = -(-(E i * omega E) * U) := by rw [hω' i]
      _ = E i * (omega E * U) := by rw [neg_mul, neg_neg, mul_assoc]
  obtain ⟨c, hc⟩ := commutant_scalar_aux h.2.1 h.2.2 hcomm
  have hUc : U = -(c • omega E) := by
    calc U = -(omega E * omega E) * U := by rw [hωω, neg_neg, one_mul]
      _ = -(omega E * (omega E * U)) := by rw [neg_mul, mul_assoc]
      _ = -(c • omega E) := by rw [hc, mul_smul_comm, mul_one]
  have hU' : Uᴴ * G * U = G := hU
  rw [hUc, neg_congr, smul_congr, omega_adj h, mul_assoc, hωω, mul_neg, mul_one, smul_neg,
    star_mul_self_eq] at hU'
  have h3 : ((Complex.normSq c : ℝ) : ℂ) • G = -G := neg_eq_iff_eq_neg.mp hU'
  have h2 : (((1 + Complex.normSq c : ℝ)) : ℂ) • G = 0 := by
    rw [Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul, h3, add_neg_cancel]
  rcases smul_eq_zero.mp h2 with h4 | h4
  · have h5 : (1 + Complex.normSq c : ℝ) = 0 := by exact_mod_cast h4
    have h6 := Complex.normSq_nonneg c
    linarith
  · exact hne h4

/-- Rescaling a congruence with positive real factor to a unitary. -/
theorem scale_unitary {G V : Matrix (Fin 4) (Fin 4) ℂ} {r : ℝ} (hr : 0 < r)
    (hV : Vᴴ * G * V = (r : ℂ) • G) : ∃ s : ℝ, IsUnitaryFor G ((s : ℂ) • V) := by
  obtain ⟨t, ht0, ht⟩ : ∃ t : ℝ, t ≠ 0 ∧ t * t = r :=
    ⟨Real.sqrt r, (Real.sqrt_pos.mpr hr).ne', Real.mul_self_sqrt hr.le⟩
  refine ⟨t⁻¹, ?_⟩
  have hstar : star ((t⁻¹ : ℝ) : ℂ) = ((t⁻¹ : ℝ) : ℂ) := Complex.conj_ofReal _
  have hreal : t⁻¹ * t⁻¹ * r = 1 := by
    rw [← ht]
    field_simp
  have hs : ((t⁻¹ : ℝ) : ℂ) * ((t⁻¹ : ℝ) : ℂ) * (r : ℂ) = 1 := by exact_mod_cast hreal
  show (((t⁻¹ : ℝ) : ℂ) • V)ᴴ * G * (((t⁻¹ : ℝ) : ℂ) • V) = G
  rw [smul_congr, hV, smul_smul, hstar, hs, one_smul]

/-- 20 -/
theorem clifford_conj_unitary_aux {G : Matrix (Fin 4) (Fin 4) ℂ} {E E' : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    (hG : Gᴴ = G) (hne : G ≠ 0) (h : IsCliffordFor G E) (h' : IsCliffordFor G E') :
    ∃ U : Matrix (Fin 4) (Fin 4) ℂ, IsUnitaryFor G U ∧
      ((∀ i, E' i * U = U * E i) ∨ (∀ i, E' i * U = -(U * E i))) := by
  have hf : IsCliffordFamily E := h.2
  have hf' : IsCliffordFamily E' := h'.2
  obtain ⟨S, hSdet, hS⟩ := pauli_aux hf hf'
  have hG' : (Sᴴ * G * S)ᴴ = Sᴴ * G * S := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hG, mul_assoc]
  have hsa : ∀ i, IsSelfAdjointFor (Sᴴ * G * S) (E i) := by
    intro i
    show (E i)ᴴ * (Sᴴ * G * S) = Sᴴ * G * S * E i
    calc (E i)ᴴ * (Sᴴ * G * S) = (S * E i)ᴴ * G * S := by
          rw [Matrix.conjTranspose_mul]
          simp only [mul_assoc]
      _ = (E' i * S)ᴴ * G * S := by rw [hS i]
      _ = Sᴴ * ((E' i)ᴴ * G) * S := by
          rw [Matrix.conjTranspose_mul]
          simp only [mul_assoc]
      _ = Sᴴ * (G * E' i) * S := by rw [cf_sa h' i]
      _ = Sᴴ * G * (E' i * S) := by simp only [mul_assoc]
      _ = Sᴴ * G * (S * E i) := by rw [hS i]
      _ = Sᴴ * G * S * E i := by simp only [mul_assoc]
  obtain ⟨c, hc⟩ := form_unique_of_ne_zero hG hG' hne h hsa
  have hGdet : G.det ≠ 0 := clifford_det_ne_zero h hne
  have hdet : (Sᴴ * G * S).det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose]
    exact mul_ne_zero (mul_ne_zero (star_ne_zero.mpr hSdet) hGdet) hSdet
  have hc0 : c ≠ 0 := by
    intro hc0
    apply hdet
    rw [hc, hc0, Complex.ofReal_zero, zero_smul]
    simp
  rcases lt_or_gt_of_ne hc0 with hneg | hpos
  · -- negative scale: compose with the fourfold product
    have e1 : (S * omega E)ᴴ * G * (S * omega E) = ((-c : ℝ) : ℂ) • G := by
      calc (S * omega E)ᴴ * G * (S * omega E)
          = (omega E)ᴴ * (Sᴴ * G * S) * omega E := by
            rw [Matrix.conjTranspose_mul]
            simp only [mul_assoc]
        _ = (omega E)ᴴ * ((c : ℂ) • G) * omega E := by rw [hc]
        _ = (c : ℂ) • ((omega E)ᴴ * G * omega E) := by rw [mul_smul_comm, smul_mul_assoc]
        _ = (c : ℂ) • (G * (omega E * omega E)) := by rw [omega_adj h, mul_assoc]
        _ = ((-c : ℝ) : ℂ) • G := by
            rw [omega_sq hf, mul_neg, mul_one, smul_neg, Complex.ofReal_neg, neg_smul]
    obtain ⟨s, hs⟩ := scale_unitary (neg_pos.mpr hneg) e1
    refine ⟨(s : ℂ) • (S * omega E), hs, Or.inr (fun i => ?_)⟩
    calc E' i * ((s : ℂ) • (S * omega E)) = (s : ℂ) • (E' i * S * omega E) := by
          rw [mul_smul_comm, mul_assoc]
      _ = (s : ℂ) • (S * (E i * omega E)) := by rw [hS i, mul_assoc]
      _ = (s : ℂ) • (S * -(omega E * E i)) := by rw [omega_anti hf i]
      _ = -((s : ℂ) • (S * omega E) * E i) := by
          rw [mul_neg, smul_neg, smul_mul_assoc, mul_assoc]
  · obtain ⟨s, hs⟩ := scale_unitary hpos hc
    exact ⟨(s : ℂ) • S, hs, Or.inl (fun i => by rw [mul_smul_comm, smul_mul_assoc, hS i])⟩

end

end TwistedClifford
