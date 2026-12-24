module

public import Mathlib
public import TwistedClifford.Controls

@[expose] public section

namespace TwistedClifford

open Matrix Complex

/-!
# The multiplication torus against the six products of two and the fourfold product

For a Clifford family `E`, `lorentz E` is the real span of the six products `E i * E j`, `i < j`,
and `omega E` is the fourfold product. Write `ω` for `omega E`.

* `extB_biv_sq`: an element `B` of `lorentz E` has `B * B = α • 1 + β • ω` with `α`, `β` real;
  `ω` commutes with `B` and squares to `-1`.
* `extB_dilation_core`, `torus_lorentz_dilation_aux` (statement 25): from
  `B + δ • (I • ω) = I • D x` one gets `D x * D x = (δ² - α) • 1 - β • ω + 2δ • (D x * ω)`
  (`extB_H1`) and, multiplying by `ω`, `D x * D x * ω = (δ² - α) • ω + β • 1 - 2δ • D x`
  (`extB_core1`). Eliminating the diagonal entry of `ω` gives, for each diagonal entry `d` of
  `D x`, `(d² - (δ² - α))² = -(2δd - β)²` (`extB_diag`). At the two real places both sides are
  squares of real numbers with opposite signs, so both vanish: `α = δ² - x₁²`, `β = 2δx₁` and
  `x₂² = x₁²`. The trace of the hypothesis gives `x₁ + x₂ + 2 re z = 0`, and the identity at the
  complex place becomes `(z - x₁)² ((z + x₁)² + 4δ²) = 0`. If `z = x₁` everything vanishes;
  otherwise `re z = -x₁`, `im z = ±2δ` and `x₂ = x₁`.
* `torus_lorentz_aux` (statement 26) is the case `δ = 0`; `time_generator_aux` (statement 27) is
  the case `x = (0, 0, v * I)`.
* `exists_aligned`, the existence half of statement 28: for the explicit Clifford set `canE` of
  `twisted 1 (-1) 1`, `canE 0 * canE 1 = I • D (1, 1, -1)` (`extB_can01`) and
  `-(1/2) • (canE 2 * canE 3) - (1/2) • (I • omega canE) = I • D (0, 0, I)` (`extB_can_time`).
  The congruences of `Existence.lean`, a diagonal scaling and the exchange of the two real
  coordinates, commute with these two torus elements, so they carry `canE` to a Clifford set
  of `twisted g₀ g₁ g` with the same two properties (`extB_aligned_conj`).
* `quartic_aligned_aux`: the case of the roots of `x⁴ = x + 1`.

The forms of statements 28, 29 and 31 that are compared are in `ControlsExt.lean`. Helper lemmas
carry the prefix `extB_`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ### Words in a Clifford family -/

/-- The relations of a Clifford family, in rewriting form: squares, swaps of adjacent members,
and both again with a trailing factor. -/
theorem extB_rels {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E) :
    (E 0 * E 0 = 1 ∧ E 1 * E 1 = 1 ∧ E 2 * E 2 = 1 ∧ E 3 * E 3 = -1) ∧
    (E 1 * E 0 = -(E 0 * E 1) ∧ E 2 * E 0 = -(E 0 * E 2) ∧ E 3 * E 0 = -(E 0 * E 3) ∧
      E 2 * E 1 = -(E 1 * E 2) ∧ E 3 * E 1 = -(E 1 * E 3) ∧ E 3 * E 2 = -(E 2 * E 3)) ∧
    ((∀ z : Matrix (Fin 4) (Fin 4) ℂ, E 0 * (E 0 * z) = z) ∧
      (∀ z : Matrix (Fin 4) (Fin 4) ℂ, E 1 * (E 1 * z) = z) ∧
      (∀ z : Matrix (Fin 4) (Fin 4) ℂ, E 2 * (E 2 * z) = z) ∧
      (∀ z : Matrix (Fin 4) (Fin 4) ℂ, E 3 * (E 3 * z) = -z)) ∧
    ((∀ z : Matrix (Fin 4) (Fin 4) ℂ, E 1 * (E 0 * z) = -(E 0 * (E 1 * z))) ∧
      (∀ z : Matrix (Fin 4) (Fin 4) ℂ, E 2 * (E 0 * z) = -(E 0 * (E 2 * z))) ∧
      (∀ z : Matrix (Fin 4) (Fin 4) ℂ, E 3 * (E 0 * z) = -(E 0 * (E 3 * z))) ∧
      (∀ z : Matrix (Fin 4) (Fin 4) ℂ, E 2 * (E 1 * z) = -(E 1 * (E 2 * z))) ∧
      (∀ z : Matrix (Fin 4) (Fin 4) ℂ, E 3 * (E 1 * z) = -(E 1 * (E 3 * z))) ∧
      (∀ z : Matrix (Fin 4) (Fin 4) ℂ, E 3 * (E 2 * z) = -(E 2 * (E 3 * z)))) := by
  obtain ⟨hsq, hac⟩ := h
  have s0 : E 0 * E 0 = 1 := by rw [hsq 0, eta_zero, one_smul]
  have s1 : E 1 * E 1 = 1 := by rw [hsq 1, eta_one, one_smul]
  have s2 : E 2 * E 2 = 1 := by rw [hsq 2, eta_two, one_smul]
  have s3 : E 3 * E 3 = -1 := by rw [hsq 3, eta_three, neg_smul, one_smul]
  have r10 : E 1 * E 0 = -(E 0 * E 1) := eq_neg_of_add_eq_zero_left (hac 1 0 (by decide))
  have r20 : E 2 * E 0 = -(E 0 * E 2) := eq_neg_of_add_eq_zero_left (hac 2 0 (by decide))
  have r30 : E 3 * E 0 = -(E 0 * E 3) := eq_neg_of_add_eq_zero_left (hac 3 0 (by decide))
  have r21 : E 2 * E 1 = -(E 1 * E 2) := eq_neg_of_add_eq_zero_left (hac 2 1 (by decide))
  have r31 : E 3 * E 1 = -(E 1 * E 3) := eq_neg_of_add_eq_zero_left (hac 3 1 (by decide))
  have r32 : E 3 * E 2 = -(E 2 * E 3) := eq_neg_of_add_eq_zero_left (hac 3 2 (by decide))
  refine ⟨⟨s0, s1, s2, s3⟩, ⟨r10, r20, r30, r21, r31, r32⟩, ⟨?_, ?_, ?_, ?_⟩,
    ⟨assoc_anti r10, assoc_anti r20, assoc_anti r30, assoc_anti r21, assoc_anti r31,
      assoc_anti r32⟩⟩
  · intro z
    rw [← mul_assoc, s0, one_mul]
  · intro z
    rw [← mul_assoc, s1, one_mul]
  · intro z
    rw [← mul_assoc, s2, one_mul]
  · intro z
    rw [← mul_assoc, s3, neg_mul, one_mul]

/-- The fourfold product squares to `-1`. -/
theorem extB_omega_sq {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E) :
    omega E * omega E = -1 := by
  obtain ⟨⟨s0, s1, s2, s3⟩, ⟨r10, r20, r30, r21, r31, r32⟩, ⟨s0', s1', s2', s3'⟩,
    ⟨r10', r20', r30', r21', r31', r32'⟩⟩ := extB_rels h
  simp only [omega, mul_assoc, mul_add, add_mul, smul_mul_assoc, mul_smul_comm,
    s0, s1, s2, s3, r10, r20, r30, r21, r31, r32, s0', s1', s2', s3',
    r10', r20', r30', r21', r31', r32', mul_neg, neg_mul, neg_neg, mul_one, one_mul]

/-- The square of a real combination of the six products. -/
theorem extB_biv_sq {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E)
    (c01 c02 c03 c12 c13 c23 : ℝ) :
    ((c01 : ℂ) • (E 0 * E 1) + (c02 : ℂ) • (E 0 * E 2) + (c03 : ℂ) • (E 0 * E 3) +
        (c12 : ℂ) • (E 1 * E 2) + (c13 : ℂ) • (E 1 * E 3) + (c23 : ℂ) • (E 2 * E 3)) *
      ((c01 : ℂ) • (E 0 * E 1) + (c02 : ℂ) • (E 0 * E 2) + (c03 : ℂ) • (E 0 * E 3) +
        (c12 : ℂ) • (E 1 * E 2) + (c13 : ℂ) • (E 1 * E 3) + (c23 : ℂ) • (E 2 * E 3)) =
      ((-c01 ^ 2 - c02 ^ 2 + c03 ^ 2 - c12 ^ 2 + c13 ^ 2 + c23 ^ 2 : ℝ) : ℂ) •
          (1 : Matrix (Fin 4) (Fin 4) ℂ) +
        ((2 * (c01 * c23 - c02 * c13 + c03 * c12) : ℝ) : ℂ) • omega E := by
  obtain ⟨⟨s0, s1, s2, s3⟩, ⟨r10, r20, r30, r21, r31, r32⟩, ⟨s0', s1', s2', s3'⟩,
    ⟨r10', r20', r30', r21', r31', r32'⟩⟩ := extB_rels h
  simp only [omega, mul_assoc, mul_add, add_mul, smul_mul_assoc, mul_smul_comm,
    s0, s1, s2, s3, r10, r20, r30, r21, r31, r32, s0', s1', s2', s3',
    r10', r20', r30', r21', r31', r32', mul_neg, neg_mul, neg_neg, mul_one, one_mul]
  push_cast
  module

/-- Right multiplication by the fourfold product permutes the six products. -/
theorem extB_biv_mul_omega {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E)
    (c01 c02 c03 c12 c13 c23 : ℂ) :
    (c01 • (E 0 * E 1) + c02 • (E 0 * E 2) + c03 • (E 0 * E 3) +
        c12 • (E 1 * E 2) + c13 • (E 1 * E 3) + c23 • (E 2 * E 3)) * omega E =
      c23 • (E 0 * E 1) + (-c13) • (E 0 * E 2) + (-c12) • (E 0 * E 3) +
        c03 • (E 1 * E 2) + c02 • (E 1 * E 3) + (-c01) • (E 2 * E 3) := by
  obtain ⟨⟨s0, s1, s2, s3⟩, ⟨r10, r20, r30, r21, r31, r32⟩, ⟨s0', s1', s2', s3'⟩,
    ⟨r10', r20', r30', r21', r31', r32'⟩⟩ := extB_rels h
  simp only [omega, mul_assoc, mul_add, add_mul, smul_mul_assoc, mul_smul_comm,
    s0, s1, s2, s3, r10, r20, r30, r21, r31, r32, s0', s1', s2', s3',
    r10', r20', r30', r21', r31', r32', mul_neg, neg_mul, neg_neg, mul_one, one_mul]
  module

/-- Left multiplication by the fourfold product gives the same permutation. -/
theorem extB_omega_mul_biv {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E)
    (c01 c02 c03 c12 c13 c23 : ℂ) :
    omega E * (c01 • (E 0 * E 1) + c02 • (E 0 * E 2) + c03 • (E 0 * E 3) +
        c12 • (E 1 * E 2) + c13 • (E 1 * E 3) + c23 • (E 2 * E 3)) =
      c23 • (E 0 * E 1) + (-c13) • (E 0 * E 2) + (-c12) • (E 0 * E 3) +
        c03 • (E 1 * E 2) + c02 • (E 1 * E 3) + (-c01) • (E 2 * E 3) := by
  obtain ⟨⟨s0, s1, s2, s3⟩, ⟨r10, r20, r30, r21, r31, r32⟩, ⟨s0', s1', s2', s3'⟩,
    ⟨r10', r20', r30', r21', r31', r32'⟩⟩ := extB_rels h
  simp only [omega, mul_assoc, mul_add, add_mul, smul_mul_assoc, mul_smul_comm,
    s0, s1, s2, s3, r10, r20, r30, r21, r31, r32, s0', s1', s2', s3',
    r10', r20', r30', r21', r31', r32', mul_neg, neg_mul, neg_neg, mul_one, one_mul]
  module

/-- The square of a combination of the four members is a scalar. -/
theorem extB_vec_sq {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E)
    (c0 c1 c2 c3 : ℂ) :
    (c0 • E 0 + c1 • E 1 + c2 • E 2 + c3 • E 3) * (c0 • E 0 + c1 • E 1 + c2 • E 2 + c3 • E 3) =
      (c0 ^ 2 + c1 ^ 2 + c2 ^ 2 - c3 ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  obtain ⟨⟨s0, s1, s2, s3⟩, ⟨r10, r20, r30, r21, r31, r32⟩, ⟨s0', s1', s2', s3'⟩,
    ⟨r10', r20', r30', r21', r31', r32'⟩⟩ := extB_rels h
  simp only [omega, mul_assoc, mul_add, add_mul, smul_mul_assoc, mul_smul_comm,
    s0, s1, s2, s3, r10, r20, r30, r21, r31, r32, s0', s1', s2', s3',
    r10', r20', r30', r21', r31', r32', mul_neg, neg_mul, neg_neg, mul_one, one_mul]
  module

/-! ### Traces -/

/-- A combination of the six products has trace zero. -/
theorem extB_trace_biv {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E)
    (c01 c02 c03 c12 c13 c23 : ℂ) :
    (c01 • (E 0 * E 1) + c02 • (E 0 * E 2) + c03 • (E 0 * E 3) +
        c12 • (E 1 * E 2) + c13 • (E 1 * E 3) + c23 • (E 2 * E 3)).trace = 0 := by
  obtain ⟨hsq, hac⟩ := h
  have t : ∀ i j : Fin 4, i ≠ j → (E i * E j).trace = 0 := by
    intro i j hij
    have h1 := congrArg Matrix.trace (hac i j hij)
    rw [Matrix.trace_add, Matrix.trace_mul_comm (E j) (E i), Matrix.trace_zero] at h1
    linear_combination h1 / 2
  simp only [Matrix.trace_add, Matrix.trace_smul, t 0 1 (by decide), t 0 2 (by decide),
    t 0 3 (by decide), t 1 2 (by decide), t 1 3 (by decide), t 2 3 (by decide), smul_zero,
    add_zero]

/-- The fourfold product has trace zero. -/
theorem extB_trace_omega {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E) :
    (omega E).trace = 0 := by
  obtain ⟨⟨s0, s1, s2, s3⟩, ⟨r10, r20, r30, r21, r31, r32⟩, ⟨s0', s1', s2', s3'⟩,
    ⟨r10', r20', r30', r21', r31', r32'⟩⟩ := extB_rels h
  have hω : omega E = E 0 * (E 1 * (E 2 * E 3)) := by simp only [omega, mul_assoc]
  have e : E 1 * (E 2 * E 3) * E 0 = -(E 0 * (E 1 * (E 2 * E 3))) := by
    simp only [mul_assoc, r10, r20, r30, r10', r20', r30', mul_neg, neg_mul, neg_neg]
  have h1 := Matrix.trace_mul_comm (E 0) (E 1 * (E 2 * E 3))
  rw [e, Matrix.trace_neg] at h1
  rw [hω]
  linear_combination h1 / 2

/-! ### Elements of the Lorentz span -/

/-- The real action on complex matrices, written with the complex scalar. -/
theorem extB_rsmul (r : ℝ) (M : Matrix (Fin 4) (Fin 4) ℂ) : r • M = (r : ℂ) • M := by
  ext i j
  simp

theorem extB_mem_lorentz (E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) {i j : Fin 4} (hij : i < j) :
    E i * E j ∈ lorentz E := by
  unfold lorentz
  exact Submodule.subset_span ⟨i, j, hij, rfl⟩

/-- Every element of the Lorentz span is a real combination of the six products. -/
theorem extB_lorentz_rep {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} {B : Matrix (Fin 4) (Fin 4) ℂ}
    (hB : B ∈ lorentz E) :
    ∃ c01 c02 c03 c12 c13 c23 : ℝ,
      B = (c01 : ℂ) • (E 0 * E 1) + (c02 : ℂ) • (E 0 * E 2) + (c03 : ℂ) • (E 0 * E 3) +
        (c12 : ℂ) • (E 1 * E 2) + (c13 : ℂ) • (E 1 * E 3) + (c23 : ℂ) • (E 2 * E 3) := by
  have key : ∀ i j : Fin 4, i < j → (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨
      (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by decide
  unfold lorentz at hB
  induction hB using Submodule.span_induction with
  | mem M hM =>
    obtain ⟨i, j, hij, rfl⟩ := hM
    rcases key i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩
    · exact ⟨1, 0, 0, 0, 0, 0, by simp⟩
    · exact ⟨0, 1, 0, 0, 0, 0, by simp⟩
    · exact ⟨0, 0, 1, 0, 0, 0, by simp⟩
    · exact ⟨0, 0, 0, 1, 0, 0, by simp⟩
    · exact ⟨0, 0, 0, 0, 1, 0, by simp⟩
    · exact ⟨0, 0, 0, 0, 0, 1, by simp⟩
  | zero => exact ⟨0, 0, 0, 0, 0, 0, by simp⟩
  | add M N _ _ ihM ihN =>
    obtain ⟨a01, a02, a03, a12, a13, a23, rfl⟩ := ihM
    obtain ⟨b01, b02, b03, b12, b13, b23, rfl⟩ := ihN
    exact ⟨a01 + b01, a02 + b02, a03 + b03, a12 + b12, a13 + b13, a23 + b23, by
      push_cast
      module⟩
  | smul r M _ ihM =>
    obtain ⟨a01, a02, a03, a12, a13, a23, rfl⟩ := ihM
    exact ⟨r * a01, r * a02, r * a03, r * a12, r * a13, r * a23, by
      rw [extB_rsmul]
      push_cast
      module⟩

/-! ### The algebra behind statement 25 -/

theorem extB_unI (B Dm W : Matrix (Fin 4) (Fin 4) ℂ) (δ : ℂ) (hx : B + δ • (I • W) = I • Dm) :
    Dm - δ • W = (-I) • B := by
  have hB : B = I • (Dm - δ • W) := by
    rw [smul_sub, smul_comm I δ W, ← hx, add_sub_cancel_right]
  rw [hB, smul_smul, neg_mul, I_mul_I, neg_neg, one_smul]

theorem extB_core0 (K W : Matrix (Fin 4) (Fin 4) ℂ) (δ a b : ℂ)
    (hKK : K * K = -(a • (1 : Matrix (Fin 4) (Fin 4) ℂ) + b • W)) (hKW : K * W = W * K)
    (hW : W * W = -1) :
    (K + δ • W) * (K + δ • W) =
      (δ ^ 2 - a) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - b • W + (2 * δ) • ((K + δ • W) * W) := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hKK, ← hKW, hW]
  module

theorem extB_core1 (Dm W : Matrix (Fin 4) (Fin 4) ℂ) (δ a b : ℂ) (hW : W * W = -1)
    (H1 : Dm * Dm =
      (δ ^ 2 - a) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - b • W + (2 * δ) • (Dm * W)) :
    Dm * Dm * W = (δ ^ 2 - a) • W + b • (1 : Matrix (Fin 4) (Fin 4) ℂ) - (2 * δ) • Dm := by
  rw [H1]
  simp only [add_mul, sub_mul, smul_mul_assoc, one_mul, mul_assoc, hW, mul_neg, mul_one]
  module

theorem extB_H1 {B Dm W : Matrix (Fin 4) (Fin 4) ℂ} {δ a b : ℂ} (hW : W * W = -1)
    (hcomm : B * W = W * B) (hsq : B * B = a • (1 : Matrix (Fin 4) (Fin 4) ℂ) + b • W)
    (hx : B + δ • (I • W) = I • Dm) :
    Dm * Dm =
      (δ ^ 2 - a) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - b • W + (2 * δ) • (Dm * W) := by
  have hK : Dm - δ • W = (-I) • B := extB_unI B Dm W δ hx
  have hKK : ((-I) • B) * ((-I) • B) = -(a • (1 : Matrix (Fin 4) (Fin 4) ℂ) + b • W) := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, hsq, neg_mul_neg, I_mul_I, neg_one_smul]
  have hKW : ((-I) • B) * W = W * ((-I) • B) := by
    rw [smul_mul_assoc, mul_smul_comm, hcomm]
  have hD : Dm = (-I) • B + δ • W := by rw [← hK, sub_add_cancel]
  rw [hD]
  exact extB_core0 _ W δ a b hKK hKW hW

/-- The diagonal entries of the two matrix identities. -/
theorem extB_diag (x : ℝ × ℝ × ℂ) (W : Matrix (Fin 4) (Fin 4) ℂ) (δ a b : ℂ)
    (H1 : D x * D x =
      (δ ^ 2 - a) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - b • W + (2 * δ) • (D x * W))
    (H2 : D x * D x * W =
      (δ ^ 2 - a) • W + b • (1 : Matrix (Fin 4) (Fin 4) ℂ) - (2 * δ) • D x)
    (k : Fin 4) :
    (dvec x k * dvec x k - (δ ^ 2 - a)) ^ 2 = -(2 * δ * dvec x k - b) ^ 2 := by
  have e1 := congrFun (congrFun H1 k) k
  have e2 := congrFun (congrFun H2 k) k
  simp only [D, Matrix.diagonal_mul_diagonal, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Matrix.diagonal_mul,
    smul_eq_mul] at e1 e2
  linear_combination (dvec x k * dvec x k - (δ ^ 2 - a)) * e1 + (2 * δ * dvec x k - b) * e2

theorem extB_complex_place (x₁ δ : ℝ) (z : ℂ)
    (hz : (z + (x₁ : ℂ)) ^ 2 + ((2 * δ : ℝ) : ℂ) ^ 2 = 0) :
    z.re = -x₁ ∧ (z.im = 2 * δ ∨ z.im = -(2 * δ)) := by
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  simp only [pow_two, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im] at hre him
  have hsv : (z.re + x₁) * z.im = 0 := by linear_combination him / 2
  rcases mul_eq_zero.mp hsv with hs | hv
  · have h2 : (z.im - 2 * δ) * (z.im + 2 * δ) = 0 := by
      linear_combination (z.re + x₁) * hs - hre
    refine ⟨by linarith, ?_⟩
    rcases mul_eq_zero.mp h2 with h | h
    · left
      linarith
    · right
      linarith
  · have h3 : (z.re + x₁) * (z.re + x₁) + (2 * δ) * (2 * δ) = 0 := by
      linear_combination hre + z.im * hv
    have h4 : (z.re + x₁) * (z.re + x₁) = 0 := by
      linarith [mul_self_nonneg (z.re + x₁), mul_self_nonneg (2 * δ)]
    have h5 : (2 * δ) * (2 * δ) = 0 := by linarith
    have h6 : z.re + x₁ = 0 := mul_self_eq_zero.mp h4
    have h7 : 2 * δ = 0 := mul_self_eq_zero.mp h5
    exact ⟨by linarith, Or.inl (by linarith)⟩

theorem extB_trace_D_re (x : ℝ × ℝ × ℂ) :
    ((D x).trace).re = x.1 + x.2.1 + 2 * x.2.2.re := by
  unfold D
  rw [Matrix.trace_diagonal, Fin.sum_univ_four, dvec_zero, dvec_one, dvec_two, dvec_three]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.star_def, Complex.conj_re]
  ring

theorem extB_D_eq_zero {x : ℝ × ℝ × ℂ} (h1 : x.1 = 0) (h2 : x.2.1 = 0) (h3 : x.2.2 = 0) :
    D x = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [D, dvec, Matrix.diagonal, h1, h2, h3]

theorem extB_delta_zero {B W : Matrix (Fin 4) (Fin 4) ℂ} {δ : ℝ} (hW : W * W = -1)
    (htr : (B * W).trace = 0) (hx : B + (δ : ℂ) • (I • W) = 0) : δ = 0 := by
  have hB : B = -((δ : ℂ) • (I • W)) := eq_neg_of_add_eq_zero_left hx
  rw [hB, neg_mul, smul_mul_assoc, smul_mul_assoc, hW, Matrix.trace_neg, Matrix.trace_smul,
    Matrix.trace_smul, Matrix.trace_neg, Matrix.trace_one] at htr
  simpa using htr

/-- Statement 25 with the fourfold product replaced by any `W` having the four properties used. -/
theorem extB_dilation_core {B W : Matrix (Fin 4) (Fin 4) ℂ} {α β δ : ℝ} {x : ℝ × ℝ × ℂ}
    (hW : W * W = -1) (hcomm : B * W = W * B)
    (hsq : B * B = (α : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) + (β : ℂ) • W)
    (htrB : B.trace = 0) (htrW : W.trace = 0) (htrBW : (B * W).trace = 0)
    (hx : B + (δ : ℂ) • (I • W) = I • D x) :
    x.1 = x.2.1 ∧ x.2.2.re = -x.1 ∧ (x.2.2.im = 2 * δ ∨ x.2.2.im = -(2 * δ)) ∧
      B * B = ((δ ^ 2 - x.1 ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) +
        ((2 * δ * x.1 : ℝ) : ℂ) • W := by
  have H1 := extB_H1 hW hcomm hsq hx
  have H2 := extB_core1 (D x) W (δ : ℂ) (α : ℂ) (β : ℂ) hW H1
  have q : ∀ k : Fin 4, (dvec x k * dvec x k - ((δ : ℂ) ^ 2 - (α : ℂ))) ^ 2 =
      -(2 * (δ : ℂ) * dvec x k - (β : ℂ)) ^ 2 := extB_diag x W (δ : ℂ) (α : ℂ) (β : ℂ) H1 H2
  -- the two real places
  have real_place : ∀ t : ℝ,
      ((t : ℂ) * (t : ℂ) - ((δ : ℂ) ^ 2 - (α : ℂ))) ^ 2 = -(2 * (δ : ℂ) * (t : ℂ) - (β : ℂ)) ^ 2 →
        t * t - (δ ^ 2 - α) = 0 ∧ 2 * δ * t - β = 0 := by
    intro t ht
    have ht' : (((t * t - (δ ^ 2 - α)) ^ 2 + (2 * δ * t - β) ^ 2 : ℝ) : ℂ) = 0 := by
      push_cast
      linear_combination ht
    have ht'' : (t * t - (δ ^ 2 - α)) ^ 2 + (2 * δ * t - β) ^ 2 = 0 := by exact_mod_cast ht'
    have h1 : (t * t - (δ ^ 2 - α)) ^ 2 = 0 := by
      linarith [sq_nonneg (t * t - (δ ^ 2 - α)), sq_nonneg (2 * δ * t - β)]
    have h2 : (2 * δ * t - β) ^ 2 = 0 := by linarith
    exact ⟨(pow_eq_zero_iff two_ne_zero).mp h1, (pow_eq_zero_iff two_ne_zero).mp h2⟩
  obtain ⟨hl0, hp0⟩ := real_place x.1 (q 0)
  obtain ⟨hl1, hp1⟩ := real_place x.2.1 (q 1)
  have hα : α = δ ^ 2 - x.1 * x.1 := by linarith
  have hβ : β = 2 * δ * x.1 := by linarith
  have hsq12 : x.2.1 * x.2.1 = x.1 * x.1 := by linarith
  -- the trace of the hypothesis
  have htr : x.1 + x.2.1 + 2 * x.2.2.re = 0 := by
    have ht := congrArg Matrix.trace hx
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, htrB,
      htrW] at ht
    simp only [smul_zero, add_zero, smul_eq_mul, mul_zero, zero_add] at ht
    have hD0 : (D x).trace = 0 := by
      rcases mul_eq_zero.mp ht.symm with h | h
      · exact absurd h I_ne_zero
      · exact h
    rw [← extB_trace_D_re x, hD0, Complex.zero_re]
  -- the complex place
  have hz : (x.2.2 - (x.1 : ℂ)) ^ 2 * ((x.2.2 + (x.1 : ℂ)) ^ 2 + ((2 * δ : ℝ) : ℂ) ^ 2) = 0 := by
    have q2 := q 2
    have hαc : (α : ℂ) = (δ : ℂ) ^ 2 - (x.1 : ℂ) * (x.1 : ℂ) := by exact_mod_cast hα
    have hβc : (β : ℂ) = 2 * (δ : ℂ) * (x.1 : ℂ) := by exact_mod_cast hβ
    rw [dvec_two, hαc, hβc] at q2
    push_cast
    linear_combination q2
  have hfin : B * B = ((δ ^ 2 - x.1 ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) +
      ((2 * δ * x.1 : ℝ) : ℂ) • W := by
    have e1 : α = δ ^ 2 - x.1 ^ 2 := by linarith
    rw [hsq, e1, hβ]
  rcases mul_eq_zero.mp hz with hA | hB'
  · -- `z = x₁`: everything vanishes
    have hzx : x.2.2 = (x.1 : ℂ) := sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hA)
    have hzre : x.2.2.re = x.1 := by rw [hzx, Complex.ofReal_re]
    have hzim : x.2.2.im = 0 := by rw [hzx, Complex.ofReal_im]
    have h21 : x.2.1 = -3 * x.1 := by linarith
    have hx1sq : x.1 * x.1 = 0 := by
      rw [h21] at hsq12
      linarith
    have hx1 : x.1 = 0 := mul_self_eq_zero.mp hx1sq
    have hx2 : x.2.1 = 0 := by rw [h21, hx1, mul_zero]
    have hz0 : x.2.2 = 0 := by rw [hzx, hx1, Complex.ofReal_zero]
    have hδ : δ = 0 := by
      apply extB_delta_zero hW htrBW
      rw [hx, extB_D_eq_zero hx1 hx2 hz0, smul_zero]
    exact ⟨by linarith, by linarith, Or.inl (by linarith), hfin⟩
  · obtain ⟨hre, him⟩ := extB_complex_place x.1 δ x.2.2 hB'
    exact ⟨by linarith, hre, him, hfin⟩

/-! ### Statements 25, 26, 27 -/

/-- 25 -/
theorem torus_lorentz_dilation_aux {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E)
    {B : Matrix (Fin 4) (Fin 4) ℂ} (hB : B ∈ lorentz E) {δ : ℝ} {x : ℝ × ℝ × ℂ}
    (hx : B + (δ : ℂ) • (I • omega E) = I • D x) :
    x.1 = x.2.1 ∧ x.2.2.re = -x.1 ∧ (x.2.2.im = 2 * δ ∨ x.2.2.im = -(2 * δ)) ∧
      B * B = ((δ ^ 2 - x.1 ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) +
        ((2 * δ * x.1 : ℝ) : ℂ) • omega E := by
  obtain ⟨c01, c02, c03, c12, c13, c23, rfl⟩ := extB_lorentz_rep hB
  exact extB_dilation_core (extB_omega_sq h)
    ((extB_biv_mul_omega h (c01 : ℂ) c02 c03 c12 c13 c23).trans
      (extB_omega_mul_biv h (c01 : ℂ) c02 c03 c12 c13 c23).symm)
    (extB_biv_sq h c01 c02 c03 c12 c13 c23) (extB_trace_biv h (c01 : ℂ) c02 c03 c12 c13 c23)
    (extB_trace_omega h)
    (by
      rw [extB_biv_mul_omega h]
      exact extB_trace_biv h _ _ _ _ _ _) hx

/-- 26 -/
theorem torus_lorentz_aux {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E)
    {x : ℝ × ℝ × ℂ} (hx : I • D x ∈ lorentz E) : ∃ t : ℝ, x = (t, t, -(t : ℂ)) := by
  have hx' : I • D x + ((0 : ℝ) : ℂ) • (I • omega E) = I • D x := by
    rw [Complex.ofReal_zero, zero_smul, add_zero]
  obtain ⟨h1, h2, h3, -⟩ := torus_lorentz_dilation_aux h hx hx'
  have him : x.2.2.im = 0 := by
    rcases h3 with h3 | h3 <;> linarith
  have hz : x.2.2 = -(x.1 : ℂ) := by
    apply Complex.ext
    · rw [h2, Complex.neg_re, Complex.ofReal_re]
    · rw [him, Complex.neg_im, Complex.ofReal_im, neg_zero]
  exact ⟨x.1, Prod.ext rfl (Prod.ext h1.symm hz)⟩

/-- 27 -/
theorem time_generator_aux {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E)
    {B : Matrix (Fin 4) (Fin 4) ℂ} (hB : B ∈ lorentz E) {δ v : ℝ}
    (hx : B + (δ : ℂ) • (I • omega E) = I • D (0, 0, (v : ℂ) * I)) :
    4 * δ ^ 2 = v ^ 2 ∧ B * B = ((v ^ 2 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  obtain ⟨-, -, h3, h4⟩ := torus_lorentz_dilation_aux h hB hx
  have hv : ((v : ℂ) * I).im = v := by rw [Complex.mul_I_im, Complex.ofReal_re]
  have h3' : v = 2 * δ ∨ v = -(2 * δ) := by
    rcases h3 with h3 | h3
    · exact Or.inl (hv.symm.trans h3)
    · exact Or.inr (hv.symm.trans h3)
  have hvv : 4 * δ ^ 2 = v ^ 2 := by
    rcases h3' with e | e <;> rw [e] <;> ring
  refine ⟨hvv, ?_⟩
  have e2 : v ^ 2 / 4 = δ ^ 2 := by linarith
  rw [h4, e2]
  simp

/-! ### Statement 28, the existence half: an aligned Clifford set -/

theorem extB_can01 : canE0 * canE1 = I • D (1, 1, -1) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [canE0, canE1, D, dvec, Matrix.diagonal, Matrix.mul_apply, Fin.sum_univ_four,
      Complex.ext_iff] <;>
    norm_num

theorem extB_can23 :
    canE2 * canE3 = !![0, -1, 0, 0; -1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [canE2, canE3, Matrix.mul_apply, Fin.sum_univ_four, Complex.ext_iff] <;>
    norm_num

theorem extB_can_omega :
    omega canE = !![0, -I, 0, 0; -I, 0, 0, 0; 0, 0, -I, 0; 0, 0, 0, I] := by
  have h : omega canE = canE0 * canE1 * (canE2 * canE3) :=
    Matrix.mul_assoc (canE0 * canE1) canE2 canE3
  rw [h, extB_can01, extB_can23]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [D, dvec, Matrix.diagonal, Matrix.mul_apply, Fin.sum_univ_four, Complex.ext_iff]

theorem extB_can_time :
    ((-1 / 2 : ℝ) : ℂ) • (canE2 * canE3) + ((-1 / 2 : ℝ) : ℂ) • (I • omega canE) =
      I • D (0, 0, I) := by
  rw [extB_can23, extB_can_omega]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [D, dvec, Matrix.diagonal, Complex.ext_iff]
  norm_num

/-- Conjugation carries the Lorentz span of a family into that of the conjugated family. -/
theorem extB_lorentz_conj {S T : Matrix (Fin 4) (Fin 4) ℂ} (hTS : T * S = 1)
    {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} {X : Matrix (Fin 4) (Fin 4) ℂ} (hX : X ∈ lorentz E) :
    S * X * T ∈ lorentz (fun i => S * E i * T) := by
  unfold lorentz at hX ⊢
  induction hX using Submodule.span_induction with
  | mem M hM =>
    obtain ⟨i, j, hij, rfl⟩ := hM
    exact Submodule.subset_span ⟨i, j, hij, (conj_mul_conj hTS (E i) (E j)).symm⟩
  | zero =>
    rw [Matrix.mul_zero, Matrix.zero_mul]
    exact Submodule.zero_mem _
  | add M N _ _ ihM ihN =>
    rw [Matrix.mul_add, Matrix.add_mul]
    exact Submodule.add_mem _ ihM ihN
  | smul r M _ ihM =>
    rw [Matrix.mul_smul, Matrix.smul_mul]
    exact Submodule.smul_mem _ r ihM

theorem extB_omega_conj {S T : Matrix (Fin 4) (Fin 4) ℂ} (hTS : T * S = 1)
    (E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) :
    omega (fun i => S * E i * T) = S * omega E * T := by
  simp only [omega, conj_mul_conj hTS]

/-- Transport of an aligned Clifford set along a congruence that fixes the two torus elements. -/
theorem extB_aligned_conj {G G' S T : Matrix (Fin 4) (Fin 4) ℂ}
    (hS : Sᴴ * G * S = G') (hST : S * T = 1) (hTS : T * S = 1)
    (hc1 : S * D (1, 1, -1) * T = D (1, 1, -1)) (hc2 : S * D (0, 0, I) * T = D (0, 0, I))
    (hE : ∃ E, IsCliffordFor G' E ∧ I • D (1, 1, -1) ∈ lorentz E ∧
      ∃ B ∈ lorentz E, ∃ δ : ℝ, B + (δ : ℂ) • (I • omega E) = I • D (0, 0, I)) :
    ∃ E, IsCliffordFor G E ∧ I • D (1, 1, -1) ∈ lorentz E ∧
      ∃ B ∈ lorentz E, ∃ δ : ℝ, B + (δ : ℂ) • (I • omega E) = I • D (0, 0, I) := by
  obtain ⟨E, hcl, h1, B, hB, δ, hBδ⟩ := hE
  refine ⟨fun i => S * E i * T, clifford_conj hS hST hTS hcl, ?_, S * B * T,
    extB_lorentz_conj hTS hB, δ, ?_⟩
  · have h1' := extB_lorentz_conj (S := S) hTS h1
    rw [Matrix.mul_smul, Matrix.smul_mul, hc1] at h1'
    exact h1'
  · rw [extB_omega_conj hTS E]
    calc S * B * T + (δ : ℂ) • (I • (S * omega E * T))
        = S * (B + (δ : ℂ) • (I • omega E)) * T := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = S * (I • D (0, 0, I)) * T := by rw [hBδ]
      _ = I • (S * D (0, 0, I) * T) := by rw [Matrix.mul_smul, Matrix.smul_mul]
      _ = I • D (0, 0, I) := by rw [hc2]

theorem extB_scale_D {s₀ s₁ t₀ t₁ : ℝ} {s t : ℂ}
    (hST : scaleMat s₀ s₁ s * scaleMat t₀ t₁ t = 1) (y : ℝ × ℝ × ℂ) :
    scaleMat s₀ s₁ s * D y * scaleMat t₀ t₁ t = D y := by
  have hc : D y * scaleMat t₀ t₁ t = scaleMat t₀ t₁ t * D y := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [scaleMat, D, dvec, Matrix.diagonal, Matrix.mul_apply, Fin.sum_univ_four] <;>
      ring1
  rw [Matrix.mul_assoc, hc, ← Matrix.mul_assoc, hST, Matrix.one_mul]

/-- The swap of the two real places fixes `D y` when the two real coordinates of `y` agree. -/
theorem extB_swap_D {y : ℝ × ℝ × ℂ} (hy : y.1 = y.2.1) : swapMat * D y * swapMat = D y := by
  have hc : D y * swapMat = swapMat * D y := by
    ext i j
    unfold D
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    fin_cases i <;> fin_cases j <;> simp [swapMat, dvec, hy]
  rw [Matrix.mul_assoc, hc, ← Matrix.mul_assoc, swapMat_mul, Matrix.one_mul]

theorem extB_can_aligned :
    ∃ E, IsCliffordFor (twisted 1 (-1) 1) E ∧ I • D (1, 1, -1) ∈ lorentz E ∧
      ∃ B ∈ lorentz E, ∃ δ : ℝ, B + (δ : ℂ) • (I • omega E) = I • D (0, 0, I) := by
  refine ⟨canE, canE_clifford, ?_, (-1 / 2 : ℝ) • (canE2 * canE3), ?_, -1 / 2, ?_⟩
  · rw [← extB_can01]
    exact extB_mem_lorentz canE (i := 0) (j := 1) (by decide)
  · exact Submodule.smul_mem _ _ (extB_mem_lorentz canE (i := 2) (j := 3) (by decide))
  · rw [extB_rsmul]
    exact extB_can_time

theorem extB_aligned_pos_neg {g₀ g₁ : ℝ} {g : ℂ} (h₀ : 0 < g₀) (h₁ : g₁ < 0) (hg : g ≠ 0) :
    ∃ E, IsCliffordFor (twisted g₀ g₁ g) E ∧ I • D (1, 1, -1) ∈ lorentz E ∧
      ∃ B ∈ lorentz E, ∃ δ : ℝ, B + (δ : ℂ) • (I • omega E) = I • D (0, 0, I) := by
  obtain ⟨a, ha, rfl⟩ : ∃ a : ℝ, a ≠ 0 ∧ a * a = g₀ :=
    ⟨Real.sqrt g₀, (Real.sqrt_pos.mpr h₀).ne', Real.mul_self_sqrt h₀.le⟩
  obtain ⟨b, hb, hb2⟩ : ∃ b : ℝ, b ≠ 0 ∧ b * b = -g₁ :=
    ⟨Real.sqrt (-g₁), (Real.sqrt_pos.mpr (neg_pos.mpr h₁)).ne',
      Real.mul_self_sqrt (neg_pos.mpr h₁).le⟩
  obtain rfl : g₁ = -(b * b) := by linarith
  have hST : scaleMat a⁻¹ b⁻¹ g⁻¹ * scaleMat a b g = 1 :=
    scaleMat_mul (inv_mul_cancel₀ ha) (inv_mul_cancel₀ hb) (inv_mul_cancel₀ hg)
  have hTS : scaleMat a b g * scaleMat a⁻¹ b⁻¹ g⁻¹ = 1 :=
    scaleMat_mul (mul_inv_cancel₀ ha) (mul_inv_cancel₀ hb) (mul_inv_cancel₀ hg)
  refine extB_aligned_conj (scaleMat_congr (s₀ := a⁻¹) (s₁ := b⁻¹) (s := g⁻¹) ?_ ?_ ?_) hST hTS
    (extB_scale_D hST _) (extB_scale_D hST _) extB_can_aligned
  · rw [show a⁻¹ * (a * a) * a⁻¹ = (a⁻¹ * a) * (a * a⁻¹) by ring, inv_mul_cancel₀ ha,
      mul_inv_cancel₀ ha, mul_one]
  · rw [show b⁻¹ * -(b * b) * b⁻¹ = -((b⁻¹ * b) * (b * b⁻¹)) by ring, inv_mul_cancel₀ hb,
      mul_inv_cancel₀ hb, mul_one]
  · exact mul_inv_cancel₀ hg

theorem extB_aligned_neg_pos {g₀ g₁ : ℝ} {g : ℂ} (h₀ : g₀ < 0) (h₁ : 0 < g₁) (hg : g ≠ 0) :
    ∃ E, IsCliffordFor (twisted g₀ g₁ g) E ∧ I • D (1, 1, -1) ∈ lorentz E ∧
      ∃ B ∈ lorentz E, ∃ δ : ℝ, B + (δ : ℂ) • (I • omega E) = I • D (0, 0, I) :=
  extB_aligned_conj (swapMat_congr g₀ g₁ g) swapMat_mul swapMat_mul (extB_swap_D rfl)
    (extB_swap_D rfl)
    (extB_aligned_pos_neg h₁ h₀ hg)

/-- The existence half of 28. -/
theorem exists_aligned {g₀ g₁ : ℝ} {g : ℂ} (hg : g ≠ 0) (h : g₀ * g₁ < 0) :
    ∃ E, IsCliffordFor (twisted g₀ g₁ g) E ∧ I • D (1, 1, -1) ∈ lorentz E ∧
      ∃ B ∈ lorentz E, ∃ δ : ℝ, B + (δ : ℂ) • (I • omega E) = I • D (0, 0, I) := by
  rcases mul_neg_iff.mp h with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact extB_aligned_pos_neg h0 h1 hg
  · exact extB_aligned_neg_pos h0 h1 hg

/-- 31, with the coefficient not named. -/
theorem quartic_aligned_aux {r₀ r₁ : ℝ} (h₀ : r₀ ^ 4 = r₀ + 1) (h₁ : r₁ ^ 4 = r₁ + 1)
    (hne : r₀ ≠ r₁) {z : ℂ} (hz : z ^ 4 = z + 1) :
    ∃ E, IsCliffordFor (twisted r₀ r₁ z) E ∧ I • D (1, 1, -1) ∈ lorentz E ∧
      ∃ B ∈ lorentz E, ∃ δ : ℝ, B + (δ : ℂ) • (I • omega E) = I • D (0, 0, I) := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    norm_num at hz
  exact exists_aligned hz0 (quartic_roots_mul_neg h₀ h₁ hne)

end TwistedClifford
