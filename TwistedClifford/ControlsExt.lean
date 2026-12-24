module

public import Mathlib
public import TwistedClifford.Extension

@[expose] public section

namespace TwistedClifford

open Matrix Complex

/-!
# Hypothesis controls and sharpened forms for statements 12 to 31

Every theorem here is kernel-checked. Three kinds:

* `<statement>_needs_<hyp>`: explicit data satisfying the remaining hypotheses for which the
  conclusion of the statement fails (the hypothesis cannot be deleted);
* `<statement>_of_<weaker>`, `<statement>_aux'`, `<statement>_iff_aux`, `..._both_...`,
  `..._sharp_aux`: a stronger form (a hypothesis is superfluous, or the conclusion can be
  sharpened); `Solution.lean` proves statements 15, 16, 20, 22, 24, 28, 29 and 31 from these;
* `<statement>_hyps_inhabited`: the hypotheses are jointly satisfiable.

Helper declarations carry the prefix `extC_`.

Main results.
* 15, 16: a Hermitian hypothesis `Gᴴ = G` is superfluous (`skew_iff_of_ne_zero`,
  `skew_trace_zero_iff_of_ne_zero`); `G ≠ 0` is needed (`skew_iff_needs_hne`,
  `skew_trace_zero_iff_needs_hne`).
* 20: neither a Hermitian hypothesis nor `G ≠ 0` is needed, and `U` can be taken invertible
  (`clifford_conj_unitary_aux'`): a nonzero form with a Clifford set is a complex multiple of a
  Hermitian form (`extC_hermitian_multiple`).
* 21, 22: `G ≠ 0` is needed; in 22 the self-adjointness part of `IsCliffordFor` is superfluous
  (`unitary_stabilizer_of_family`), in 21 it is needed.
* 24: the two conditions are necessary and sufficient (`selfAdjoint_inter_iff_sharp_aux`).
* 25: both signs of the disjunction occur (`torus_lorentz_dilation_both_signs`).
* 25, 26: the conclusions fail for four anticommuting matrices with squares `+1, +1, +1, +1`
  (`torus_lorentz_dilation_needs_signature`, `torus_lorentz_needs_signature`).
* 28, 29, 31: the coefficient `δ` is `1/2` or `-1/2` (`aligned_delta_eq`), and both values are
  attained, by Clifford sets that differ in the order of two members
  (`exists_aligned_both_delta_aux`); 28 is an equivalence (`exists_aligned_iff_aux`); in 31
  only `z ≠ 0` is used.
-/

set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

noncomputable section

/-! ## 0. Helpers and test families -/

theorem extC_canE_family : IsCliffordFamily canE := canE_clifford.2

theorem extC_canE_10 : canE 1 * canE 0 = -(canE 0 * canE 1) :=
  eq_neg_of_add_eq_zero_left (canE_clifford.2.2 1 0 (by decide))

theorem extC_not_existsUnique {α : Type} {p : α → Prop} {a b : α} (ha : p a) (hb : p b)
    (hab : a ≠ b) : ¬ ∃! x, p x := by
  rintro ⟨c, -, hu⟩
  exact hab ((hu a ha).trans (hu b hb).symm)

/-- The indicator of one subset, as a coefficient vector. -/
def extC_ind (S₀ : Finset (Fin 4)) : Finset (Fin 4) → ℂ := fun S => if S = S₀ then 1 else 0

theorem extC_ind_self (S₀ : Finset (Fin 4)) : extC_ind S₀ S₀ = 1 := ite_eq_left rfl

theorem extC_ind_ne {S S₀ : Finset (Fin 4)} (h : S ≠ S₀) : extC_ind S₀ S = 0 := ite_eq_right h

theorem extC_sum_ind (E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (S₀ : Finset (Fin 4)) :
    ∑ S, extC_ind S₀ S • cprod E S = cprod E S₀ := by
  have h : ∑ S, extC_ind S₀ S • cprod E S = extC_ind S₀ S₀ • cprod E S₀ :=
    Fintype.sum_eq_single S₀ (fun S hS => by rw [extC_ind_ne hS, zero_smul])
  rw [h, extC_ind_self, one_smul]

/-- The zero family: pairwise anticommuting, squares wrong. -/
def zeroE : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ := fun _ => 0

theorem zeroE_anti : ∀ i j, i ≠ j → zeroE i * zeroE j + zeroE j * zeroE i = 0 := by
  intro i j _
  show (0 : Matrix (Fin 4) (Fin 4) ℂ) * 0 + 0 * 0 = 0
  rw [mul_zero, add_zero]

theorem zeroE_omega : omega zeroE = 0 := by
  show (0 : Matrix (Fin 4) (Fin 4) ℂ) * 0 * 0 * 0 = 0
  rw [mul_zero]

/-- `1, 0, 0, 0`: pairwise anticommuting, squares wrong. -/
def oneE : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ := fun i => if i = 0 then 1 else 0

theorem oneE_zero : oneE 0 = 1 := ite_eq_left rfl

theorem oneE_ne {i : Fin 4} (h : i ≠ 0) : oneE i = 0 := ite_eq_right h

theorem oneE_anti : ∀ i j, i ≠ j → oneE i * oneE j + oneE j * oneE i = 0 := by
  intro i j hij
  by_cases hi : i = 0
  · have hj : j ≠ 0 := fun hj => hij (hi.trans hj.symm)
    rw [oneE_ne hj, mul_zero, zero_mul, add_zero]
  · rw [oneE_ne hi, zero_mul, mul_zero, add_zero]

/-- `1, 1, 1, I`: the squares are `eta i`, nothing anticommutes. -/
def scalE : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ := ![1, 1, 1, I • 1]

theorem scalE_sq : ∀ i, scalE i * scalE i = eta i • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  intro i
  fin_cases i
  · show (1 : Matrix (Fin 4) (Fin 4) ℂ) * 1 = eta 0 • 1
    rw [eta_zero, one_smul, mul_one]
  · show (1 : Matrix (Fin 4) (Fin 4) ℂ) * 1 = eta 1 • 1
    rw [eta_one, one_smul, mul_one]
  · show (1 : Matrix (Fin 4) (Fin 4) ℂ) * 1 = eta 2 • 1
    rw [eta_two, one_smul, mul_one]
  · show (I • (1 : Matrix (Fin 4) (Fin 4) ℂ)) * (I • 1) = eta 3 • 1
    rw [eta_three, smul_mul_assoc, mul_smul_comm, smul_smul, mul_one, Complex.I_mul_I]

theorem scalE_omega : omega scalE = I • 1 := by
  show (1 : Matrix (Fin 4) (Fin 4) ℂ) * 1 * 1 * (I • 1) = I • 1
  simp only [one_mul]

/-- A nonzero infinitesimal rotation in the `0-1` plane. -/
def rotA : Matrix (Fin 4) (Fin 4) ℝ := !![0, 2, 0, 0; -2, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

theorem rotA_skew : rotAᵀ * etaR + etaR * rotA = 0 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [rotA, etaR, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

theorem rotA_ne : rotA ≠ 0 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  norm_num [rotA] at h01

/-- A nonzero infinitesimal rotation whose first three rows sum to zero. -/
def cycA : Matrix (Fin 4) (Fin 4) ℝ := !![0, 1, -1, 0; -1, 0, 1, 0; 1, -1, 0, 0; 0, 0, 0, 0]

theorem cycA_skew : cycAᵀ * etaR + etaR * cycA = 0 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [cycA, etaR, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

theorem cycA_ne : cycA ≠ 0 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  norm_num [cycA] at h01

theorem extC_D_zero : D (0, 0, 0) = 0 := extB_D_eq_zero rfl rfl rfl

theorem extC_D_zero_v : D (0, 0, ((0 : ℝ) : ℂ) * I) = 0 :=
  extB_D_eq_zero rfl rfl (by simp)

theorem extC_canB_mem : (-1 / 2 : ℝ) • (canE2 * canE3) ∈ lorentz canE :=
  Submodule.smul_mem _ _ (extB_mem_lorentz canE (i := 2) (j := 3) (by decide))

theorem extC_canB_hx :
    (-1 / 2 : ℝ) • (canE2 * canE3) + ((-1 / 2 : ℝ) : ℂ) • (I • omega canE) = I • D (0, 0, I) := by
  rw [extB_rsmul]
  exact extB_can_time

theorem extC_canE0_trace : canE0.trace = 0 := by
  have h := trace_cprod_aux extC_canE_family (S := {0}) (Finset.singleton_ne_empty 0)
  rw [cp_0] at h
  exact h

theorem extC_canE0_unitary : IsUnitaryFor (twisted 1 (-1) 1) canE0 := by
  have h : canE0ᴴ * twisted 1 (-1) 1 = twisted 1 (-1) 1 * canE0 := canE0_sa
  show canE0ᴴ * twisted 1 (-1) 1 * canE0 = twisted 1 (-1) 1
  rw [h, mul_assoc, canE0_sq, mul_one]

theorem extC_canE0_not_scalar : ¬ ∃ c : ℂ, ‖c‖ = 1 ∧ canE0 = c • 1 := by
  rintro ⟨c, -, h⟩
  have h02 := congrFun (congrFun h 0) 2
  simp [canE0, Matrix.one_apply] at h02

theorem extC_two_not_unit : ¬ ∃ c : ℂ, ‖c‖ = 1 ∧ (2 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) = c • 1 := by
  rintro ⟨c, hc, h⟩
  have h00 := congrFun (congrFun h 0) 0
  have hc2 : c = 2 := by simpa using h00.symm
  rw [hc2, Complex.norm_two] at hc
  norm_num at hc

/-! ## 1. Statements 15, 16: `hG` is superfluous, `hne` is needed -/

/-- 15 without `hG : Gᴴ = G`. -/
theorem skew_iff_of_ne_zero {G : Matrix (Fin 4) (Fin 4) ℂ}
    {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (hne : G ≠ 0) (h : IsCliffordFor G E)
    (X : Matrix (Fin 4) (Fin 4) ℂ) :
    IsSkewFor G X ↔ ∃ c : Finset (Fin 4) → ℝ, X = ∑ S, ((c S : ℂ) * phase S) • cprod E S := by
  have hf : IsCliffordFamily E := h.2
  constructor
  · intro hX
    obtain ⟨d, hd, -⟩ := cprod_basis_aux hf X
    have hd' : X = ∑ S, d S • cprod E S := hd
    rw [hd'] at hX
    have hco := (skew_coeff hne h d).mp hX
    exact ⟨fun S => (d S).re + (d S).im, hd'.trans (Finset.sum_congr rfl (fun S _ =>
      congrArg (fun z : ℂ => z • cprod E S) (coeff_of_skew S (hco S))))⟩
  · rintro ⟨c, rfl⟩
    exact (skew_coeff hne h _).mpr (fun S => coeff_skew S (c S))

/-- 16 without `hG : Gᴴ = G`. -/
theorem skew_trace_zero_iff_of_ne_zero {G : Matrix (Fin 4) (Fin 4) ℂ}
    {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (hne : G ≠ 0) (h : IsCliffordFor G E)
    (X : Matrix (Fin 4) (Fin 4) ℂ) :
    (IsSkewFor G X ∧ X.trace = 0) ↔
      ∃ c : Finset (Fin 4) → ℝ, c ∅ = 0 ∧ X = ∑ S, ((c S : ℂ) * phase S) • cprod E S := by
  have hf : IsCliffordFamily E := h.2
  have hp : phase ∅ = I := by
    unfold phase
    exact ite_eq_right (by decide)
  constructor
  · rintro ⟨hX, htr⟩
    obtain ⟨c, hc⟩ := (skew_iff_of_ne_zero hne h X).mp hX
    refine ⟨c, ?_, hc⟩
    rw [hc, trace_sum_cprod hf, hp] at htr
    have h4 : ((c ∅ : ℝ) : ℂ) = 0 := by
      rcases mul_eq_zero.mp htr with h5 | h5
      · rcases mul_eq_zero.mp h5 with h6 | h6
        · exact h6
        · exact absurd h6 I_ne_zero
      · norm_num at h5
    exact_mod_cast h4
  · rintro ⟨c, h0, hc⟩
    refine ⟨(skew_iff_of_ne_zero hne h X).mpr ⟨c, hc⟩, ?_⟩
    rw [hc, trace_sum_cprod hf, h0]
    simp

/-- `hne` cannot be deleted from 15: for `G = 0` every matrix is skew, but `1` is not a
combination with the stated phases. -/
theorem skew_iff_needs_hne :
    ∃ (G : Matrix (Fin 4) (Fin 4) ℂ) (E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ)
      (X : Matrix (Fin 4) (Fin 4) ℂ), Gᴴ = G ∧ IsCliffordFor G E ∧
        ¬ (IsSkewFor G X ↔
          ∃ c : Finset (Fin 4) → ℝ, X = ∑ S, ((c S : ℂ) * phase S) • cprod E S) := by
  refine ⟨0, canE, 1, conjTranspose_zero, canE_clifford_zero, fun hiff => ?_⟩
  have h0 : IsSkewFor (0 : Matrix (Fin 4) (Fin 4) ℂ) 1 := by
    show (1 : Matrix (Fin 4) (Fin 4) ℂ)ᴴ * 0 + 0 * 1 = 0
    rw [mul_zero, zero_mul, add_zero]
  have h1 : IsSkewFor (twisted 1 (-1) 1) 1 :=
    (skew_iff_aux (twisted_hermitian _ _ _) tw_ne canE_clifford 1).mpr (hiff.mp h0)
  have h2 : (1 : Matrix (Fin 4) (Fin 4) ℂ)ᴴ * twisted 1 (-1) 1 + twisted 1 (-1) 1 * 1 = 0 := h1
  rw [conjTranspose_one, one_mul, mul_one, ← two_smul ℂ (twisted 1 (-1) 1)] at h2
  exact tw_ne ((smul_eq_zero.mp h2).resolve_left two_ne_zero)

/-- `hne` cannot be deleted from 16: for `G = 0` the trace-zero matrix `canE0` is skew, but it is
self-adjoint, not skew, for the nonzero form. -/
theorem skew_trace_zero_iff_needs_hne :
    ∃ (G : Matrix (Fin 4) (Fin 4) ℂ) (E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ)
      (X : Matrix (Fin 4) (Fin 4) ℂ), Gᴴ = G ∧ IsCliffordFor G E ∧
        ¬ ((IsSkewFor G X ∧ X.trace = 0) ↔
          ∃ c : Finset (Fin 4) → ℝ, c ∅ = 0 ∧
            X = ∑ S, ((c S : ℂ) * phase S) • cprod E S) := by
  refine ⟨0, canE, canE0, conjTranspose_zero, canE_clifford_zero, fun hiff => ?_⟩
  have h0 : IsSkewFor (0 : Matrix (Fin 4) (Fin 4) ℂ) canE0 := by
    show canE0ᴴ * 0 + 0 * canE0 = 0
    rw [mul_zero, zero_mul, add_zero]
  have h1 : IsSkewFor (twisted 1 (-1) 1) canE0 :=
    ((skew_trace_zero_iff_aux (twisted_hermitian _ _ _) tw_ne canE_clifford canE0).mpr
      (hiff.mp ⟨h0, extC_canE0_trace⟩)).1
  have h2 : canE0ᴴ * twisted 1 (-1) 1 + twisted 1 (-1) 1 * canE0 = 0 := h1
  have hsa : canE0ᴴ * twisted 1 (-1) 1 = twisted 1 (-1) 1 * canE0 := canE0_sa
  rw [hsa, ← two_smul ℂ (twisted 1 (-1) 1 * canE0)] at h2
  have h3 : twisted 1 (-1) 1 * canE0 = 0 := (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have h4 : twisted 1 (-1) 1 = 0 := by
    calc twisted 1 (-1) 1 = twisted 1 (-1) 1 * canE0 * canE0 := by
          rw [mul_assoc, canE0_sq, mul_one]
      _ = 0 := by rw [h3, zero_mul]
  exact tw_ne h4

/-! ## 2. Statement 20: neither `hG` nor `hne` is needed -/

/-- The complex form of `form_unique_of_det_ne_zero`: no Hermitian hypothesis, complex scalar. -/
theorem extC_form_unique_complex {G G' : Matrix (Fin 4) (Fin 4) ℂ}
    {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (hne : G ≠ 0) (h : IsCliffordFor G E)
    (h' : ∀ i, IsSelfAdjointFor G' (E i)) : ∃ c : ℂ, G' = c • G := by
  have hdet : G.det ≠ 0 := clifford_det_ne_zero h hne
  obtain ⟨hsa, hsq, hac⟩ := h
  have hsa1 : ∀ i, (E i)ᴴ * G = G * E i := hsa
  have hsa2 : ∀ i, (E i)ᴴ * G' = G' * E i := h'
  have hu : IsUnit G.det := Ne.isUnit hdet
  have hGi : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G hu
  have hiG : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G hu
  have key : ∀ i, G⁻¹ * (E i)ᴴ = E i * G⁻¹ := by
    intro i
    calc G⁻¹ * (E i)ᴴ = G⁻¹ * (E i)ᴴ * (G * G⁻¹) := by rw [hGi, mul_one]
      _ = G⁻¹ * ((E i)ᴴ * G) * G⁻¹ := by simp only [mul_assoc]
      _ = G⁻¹ * (G * E i) * G⁻¹ := by rw [hsa1 i]
      _ = G⁻¹ * G * E i * G⁻¹ := by simp only [mul_assoc]
      _ = E i * G⁻¹ := by rw [hiG, one_mul]
  have hXc : ∀ i, G⁻¹ * G' * E i = E i * (G⁻¹ * G') := by
    intro i
    calc G⁻¹ * G' * E i = G⁻¹ * (G' * E i) := by rw [mul_assoc]
      _ = G⁻¹ * ((E i)ᴴ * G') := by rw [hsa2 i]
      _ = G⁻¹ * (E i)ᴴ * G' := by rw [mul_assoc]
      _ = E i * G⁻¹ * G' := by rw [key i]
      _ = E i * (G⁻¹ * G') := by rw [mul_assoc]
  obtain ⟨c, hc⟩ := commutant_scalar_aux hsq hac hXc
  refine ⟨c, ?_⟩
  calc G' = G * G⁻¹ * G' := by rw [hGi, one_mul]
    _ = G * (G⁻¹ * G') := by rw [mul_assoc]
    _ = G * (c • 1) := by rw [hc]
    _ = c • G := by rw [mul_smul_comm, mul_one]

/-- **A nonzero form with a Clifford set is a complex multiple of a Hermitian form.** -/
theorem extC_hermitian_multiple {G : Matrix (Fin 4) (Fin 4) ℂ}
    {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (hne : G ≠ 0) (h : IsCliffordFor G E) :
    ∃ c : ℂ, c ≠ 0 ∧ (c • G)ᴴ = c • G := by
  have hsaH : ∀ i, IsSelfAdjointFor Gᴴ (E i) := by
    intro i
    have e : (E i)ᴴ * G = G * E i := h.1 i
    have e2 := congrArg Matrix.conjTranspose e
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose] at e2
    exact e2.symm
  obtain ⟨ν, hν⟩ := extC_form_unique_complex hne h hsaH
  have hνν : (star ν * ν) • G = G := by
    have h2 := congrArg Matrix.conjTranspose hν
    rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_smul, hν, smul_smul] at h2
    exact h2.symm
  have hνν1 : star ν * ν = 1 := by
    have h2 : (star ν * ν - 1) • G = 0 := by rw [sub_smul, one_smul, hνν, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hne)
  by_cases h1 : 1 + ν = 0
  · have hν1 : ν = -1 := by linear_combination h1
    refine ⟨I, I_ne_zero, ?_⟩
    rw [Matrix.conjTranspose_smul, hν, hν1, smul_smul, Complex.star_def, Complex.conj_I]
    congr 1
    ring
  · refine ⟨1 + ν, h1, ?_⟩
    rw [Matrix.conjTranspose_smul, hν, smul_smul]
    congr 1
    rw [star_add, star_one]
    linear_combination hνν1

theorem extC_unitary_of_smul {G U : Matrix (Fin 4) (Fin 4) ℂ} {c : ℂ} (hc : c ≠ 0)
    (hU : IsUnitaryFor (c • G) U) : IsUnitaryFor G U := by
  have h : Uᴴ * (c • G) * U = c • G := hU
  rw [mul_smul_comm, smul_mul_assoc] at h
  exact (smul_right_inj hc).mp h

/-- 20 with `hG` and `hne` deleted, and `U` invertible.  (For `G = 0` every `U` is unitary, so the
statement reduces to `pauli_aux`; for `G ≠ 0` the form is a complex multiple of a Hermitian one.) -/
theorem clifford_conj_unitary_aux' {G : Matrix (Fin 4) (Fin 4) ℂ}
    {E E' : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFor G E)
    (h' : IsCliffordFor G E') :
    ∃ U : Matrix (Fin 4) (Fin 4) ℂ, U.det ≠ 0 ∧ IsUnitaryFor G U ∧
      ((∀ i, E' i * U = U * E i) ∨ (∀ i, E' i * U = -(U * E i))) := by
  by_cases hne : G = 0
  · have hf : IsCliffordFamily E := h.2
    have hf' : IsCliffordFamily E' := h'.2
    obtain ⟨S, hS, hSE⟩ := pauli_aux hf hf'
    refine ⟨S, hS, ?_, Or.inl hSE⟩
    show Sᴴ * G * S = G
    rw [hne, mul_zero, zero_mul]
  · obtain ⟨c, hc0, hcH⟩ := extC_hermitian_multiple hne h
    have hcG : c • G ≠ 0 := smul_ne_zero hc0 hne
    have hE : IsCliffordFor (c • G) E :=
      ⟨fun i => selfAdjoint_smul_form c (h.1 i), h.2.1, h.2.2⟩
    have hE' : IsCliffordFor (c • G) E' :=
      ⟨fun i => selfAdjoint_smul_form c (h'.1 i), h'.2.1, h'.2.2⟩
    obtain ⟨U, hU, hUE⟩ := clifford_conj_unitary_aux hcH hcG hE hE'
    have hU' : IsUnitaryFor G U := extC_unitary_of_smul hc0 hU
    refine ⟨U, ?_, hU', hUE⟩
    intro hdet
    have hG : Uᴴ * G * U = G := hU'
    have h3 := congrArg Matrix.det hG
    rw [Matrix.det_mul, hdet, mul_zero] at h3
    exact clifford_det_ne_zero h hne h3.symm

/-! ## 3. Statements 21, 22 -/

/-- `hne` cannot be deleted from 21: for `G = 0` the fourfold product conjugates the set to its
negative. -/
theorem clifford_not_conj_neg_needs_hne :
    ∃ (G : Matrix (Fin 4) (Fin 4) ℂ) (E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ),
      IsCliffordFor G E ∧
        ∃ U : Matrix (Fin 4) (Fin 4) ℂ, IsUnitaryFor G U ∧ ∀ i, E i * U = -(U * E i) := by
  refine ⟨0, canE, canE_clifford_zero, omega canE, ?_, fun i => omega_anti extC_canE_family i⟩
  show (omega canE)ᴴ * 0 * omega canE = 0
  rw [mul_zero, zero_mul]

/-- The Clifford hypothesis cannot be deleted from 21: `E = 0`, `U = 1`. -/
theorem clifford_not_conj_neg_needs_h :
    ∃ (G : Matrix (Fin 4) (Fin 4) ℂ) (E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ), G ≠ 0 ∧
      ∃ U : Matrix (Fin 4) (Fin 4) ℂ, IsUnitaryFor G U ∧ ∀ i, E i * U = -(U * E i) := by
  refine ⟨twisted 1 (-1) 1, zeroE, tw_ne, 1, ?_, fun i => ?_⟩
  · show (1 : Matrix (Fin 4) (Fin 4) ℂ)ᴴ * twisted 1 (-1) 1 * 1 = twisted 1 (-1) 1
    rw [conjTranspose_one, one_mul, mul_one]
  · show (0 : Matrix (Fin 4) (Fin 4) ℂ) * 1 = -(1 * 0)
    rw [zero_mul, mul_zero, neg_zero]

theorem extC_canOmega_unitary : (omega canE)ᴴ * omega canE = 1 := by
  rw [extB_can_omega]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply, Matrix.one_apply,
      Complex.ext_iff]

/-- The self-adjointness part of `IsCliffordFor` cannot be deleted from 21: for the form `1` the
fourfold product of `canE` is unitary. -/
theorem clifford_not_conj_neg_needs_selfAdjoint :
    ∃ (G : Matrix (Fin 4) (Fin 4) ℂ) (E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ), G ≠ 0 ∧
      IsCliffordFamily E ∧
        ∃ U : Matrix (Fin 4) (Fin 4) ℂ, IsUnitaryFor G U ∧ ∀ i, E i * U = -(U * E i) := by
  refine ⟨1, canE, one_ne_zero, extC_canE_family, omega canE, ?_,
    fun i => omega_anti extC_canE_family i⟩
  show (omega canE)ᴴ * 1 * omega canE = 1
  rw [mul_one]
  exact extC_canOmega_unitary

/-- 22 with `IsCliffordFor G E` weakened to `IsCliffordFamily E`: self-adjointness is not used. -/
theorem unitary_stabilizer_of_family {G : Matrix (Fin 4) (Fin 4) ℂ}
    {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (hne : G ≠ 0) (h : IsCliffordFamily E)
    {U : Matrix (Fin 4) (Fin 4) ℂ} (hU : IsUnitaryFor G U) (hc : ∀ i, E i * U = U * E i) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ U = c • 1 := by
  obtain ⟨c, hUc⟩ := commutant_scalar_aux h.1 h.2 (fun i => (hc i).symm)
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

/-- `hne` cannot be deleted from 22: `G = 0`, `U = 2`. -/
theorem unitary_stabilizer_needs_hne :
    ∃ (G : Matrix (Fin 4) (Fin 4) ℂ) (E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ)
      (U : Matrix (Fin 4) (Fin 4) ℂ), IsCliffordFor G E ∧ IsUnitaryFor G U ∧
        (∀ i, E i * U = U * E i) ∧ ¬ ∃ c : ℂ, ‖c‖ = 1 ∧ U = c • 1 := by
  refine ⟨0, canE, (2 : ℂ) • 1, canE_clifford_zero, ?_, fun i => ?_, extC_two_not_unit⟩
  · show ((2 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ))ᴴ * 0 * ((2 : ℂ) • 1) = 0
    rw [mul_zero, zero_mul]
  · rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

/-- `hU` cannot be deleted from 22: `U = 2` commutes with everything. -/
theorem unitary_stabilizer_needs_hU :
    ∃ (G : Matrix (Fin 4) (Fin 4) ℂ) (E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ)
      (U : Matrix (Fin 4) (Fin 4) ℂ), G ≠ 0 ∧ IsCliffordFor G E ∧
        (∀ i, E i * U = U * E i) ∧ ¬ ∃ c : ℂ, ‖c‖ = 1 ∧ U = c • 1 := by
  refine ⟨twisted 1 (-1) 1, canE, (2 : ℂ) • 1, tw_ne, canE_clifford, fun i => ?_,
    extC_two_not_unit⟩
  rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

/-- `hc` cannot be deleted from 22: `canE0` is unitary for the form and not a scalar. -/
theorem unitary_stabilizer_needs_hc :
    ∃ (G : Matrix (Fin 4) (Fin 4) ℂ) (E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ)
      (U : Matrix (Fin 4) (Fin 4) ℂ), G ≠ 0 ∧ IsCliffordFor G E ∧ IsUnitaryFor G U ∧
        ¬ ∃ c : ℂ, ‖c‖ = 1 ∧ U = c • 1 :=
  ⟨twisted 1 (-1) 1, canE, canE0, tw_ne, canE_clifford, extC_canE0_unitary,
    extC_canE0_not_scalar⟩

/-- The Clifford relations cannot be deleted from 22: `E i = 1`. -/
theorem unitary_stabilizer_needs_h :
    ∃ (G : Matrix (Fin 4) (Fin 4) ℂ) (E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ)
      (U : Matrix (Fin 4) (Fin 4) ℂ), G ≠ 0 ∧ IsUnitaryFor G U ∧ (∀ i, E i * U = U * E i) ∧
        ¬ ∃ c : ℂ, ‖c‖ = 1 ∧ U = c • 1 := by
  refine ⟨twisted 1 (-1) 1, fun _ => 1, canE0, tw_ne, extC_canE0_unitary, fun i => ?_,
    extC_canE0_not_scalar⟩
  show (1 : Matrix (Fin 4) (Fin 4) ℂ) * canE0 = canE0 * 1
  rw [one_mul, mul_one]

/-! ## 4. Statements 12, 13, 14, 17, 18: the two halves of `IsCliffordFamily` -/

/-- The squares cannot be deleted from 12: the zero family. -/
theorem cprod_basis_needs_squares :
    ∃ E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ, (∀ i j, i ≠ j → E i * E j + E j * E i = 0) ∧
      ∃ X : Matrix (Fin 4) (Fin 4) ℂ,
        ¬ ∃! c : Finset (Fin 4) → ℂ, X = ∑ S, c S • cprod E S := by
  refine ⟨zeroE, zeroE_anti, 0, ?_⟩
  refine extC_not_existsUnique
    (p := fun c : Finset (Fin 4) → ℂ =>
      (0 : Matrix (Fin 4) (Fin 4) ℂ) = ∑ S, c S • cprod zeroE S)
    (a := extC_ind {0}) (b := 0) ?_ ?_ ?_
  · show (0 : Matrix (Fin 4) (Fin 4) ℂ) = ∑ S, extC_ind {0} S • cprod zeroE S
    rw [extC_sum_ind, cp_0, show zeroE 0 = 0 from rfl]
  · show (0 : Matrix (Fin 4) (Fin 4) ℂ) = ∑ S, (0 : Finset (Fin 4) → ℂ) S • cprod zeroE S
    simp
  · intro h
    have h1 : extC_ind {0} {0} = (0 : ℂ) := congrFun h {0}
    rw [extC_ind_self] at h1
    exact one_ne_zero h1

/-- The anticommutation cannot be deleted from 12: scalar members. -/
theorem cprod_basis_needs_anticomm :
    ∃ E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ,
      (∀ i, E i * E i = eta i • (1 : Matrix (Fin 4) (Fin 4) ℂ)) ∧
        ∃ X : Matrix (Fin 4) (Fin 4) ℂ,
          ¬ ∃! c : Finset (Fin 4) → ℂ, X = ∑ S, c S • cprod E S := by
  refine ⟨scalE, scalE_sq, 1, ?_⟩
  refine extC_not_existsUnique
    (p := fun c : Finset (Fin 4) → ℂ =>
      (1 : Matrix (Fin 4) (Fin 4) ℂ) = ∑ S, c S • cprod scalE S)
    (a := extC_ind ∅) (b := extC_ind {0}) ?_ ?_ ?_
  · show (1 : Matrix (Fin 4) (Fin 4) ℂ) = ∑ S, extC_ind ∅ S • cprod scalE S
    rw [extC_sum_ind, cp_e]
  · show (1 : Matrix (Fin 4) (Fin 4) ℂ) = ∑ S, extC_ind {0} S • cprod scalE S
    rw [extC_sum_ind, cp_0, show scalE 0 = 1 from rfl]
  · intro h
    have h1 : extC_ind ∅ ∅ = extC_ind {0} ∅ := congrFun h ∅
    rw [extC_ind_self, extC_ind_ne (S := ∅) (S₀ := {0}) (Finset.singleton_ne_empty 0).symm] at h1
    exact one_ne_zero h1

/-- The squares cannot be deleted from 13. -/
theorem trace_cprod_needs_squares :
    ∃ E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ, (∀ i j, i ≠ j → E i * E j + E j * E i = 0) ∧
      ∃ S : Finset (Fin 4), S ≠ ∅ ∧ (cprod E S).trace ≠ 0 := by
  refine ⟨oneE, oneE_anti, {0}, Finset.singleton_ne_empty 0, ?_⟩
  rw [cp_0, oneE_zero, tr_one]
  norm_num

/-- The anticommutation cannot be deleted from 13. -/
theorem trace_cprod_needs_anticomm :
    ∃ E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ,
      (∀ i, E i * E i = eta i • (1 : Matrix (Fin 4) (Fin 4) ℂ)) ∧
        ∃ S : Finset (Fin 4), S ≠ ∅ ∧ (cprod E S).trace ≠ 0 := by
  refine ⟨scalE, scalE_sq, {0}, Finset.singleton_ne_empty 0, ?_⟩
  rw [cp_0, show scalE 0 = 1 from rfl, tr_one]
  norm_num

/-- `hS` cannot be deleted from 13: the empty product is `1`. -/
theorem trace_cprod_needs_hS : (cprod canE ∅).trace ≠ 0 := by
  rw [cp_e, tr_one]
  norm_num

/-- The squares cannot be deleted from 14. -/
theorem pauli_needs_squares :
    ∃ E E' : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ, (∀ i j, i ≠ j → E i * E j + E j * E i = 0) ∧
      IsCliffordFamily E' ∧
        ¬ ∃ S : Matrix (Fin 4) (Fin 4) ℂ, S.det ≠ 0 ∧ ∀ i, E' i * S = S * E i := by
  refine ⟨zeroE, canE, zeroE_anti, extC_canE_family, ?_⟩
  rintro ⟨S, hdet, hS⟩
  have h0 : canE0 * S = S * 0 := hS 0
  rw [mul_zero] at h0
  have hS0 : S = 0 := by
    calc S = canE0 * (canE0 * S) := by rw [← mul_assoc, canE0_sq, one_mul]
      _ = 0 := by rw [h0, mul_zero]
  apply hdet
  rw [hS0]
  simp

/-- The anticommutation cannot be deleted from 14. -/
theorem pauli_needs_anticomm :
    ∃ E E' : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ,
      (∀ i, E i * E i = eta i • (1 : Matrix (Fin 4) (Fin 4) ℂ)) ∧ IsCliffordFamily E' ∧
        ¬ ∃ S : Matrix (Fin 4) (Fin 4) ℂ, S.det ≠ 0 ∧ ∀ i, E' i * S = S * E i := by
  refine ⟨scalE, canE, scalE_sq, extC_canE_family, ?_⟩
  rintro ⟨S, hdet, hS⟩
  have h0 : canE0 * S = S * 1 := hS 0
  have h1 : canE1 * S = S * 1 := hS 1
  rw [mul_one] at h0 h1
  have h2 : (canE0 * canE1 + canE1 * canE0) * S = S + S := by
    rw [add_mul, mul_assoc, h1, h0, mul_assoc, h0, h1]
  rw [canE_01, zero_mul, ← two_smul ℂ S] at h2
  have hS0 : S = 0 := (smul_eq_zero.mp h2.symm).resolve_left two_ne_zero
  apply hdet
  rw [hS0]
  simp

/-- The squares cannot be deleted from 17: for the zero family every `A` works. -/
theorem lorentz_action_needs_squares :
    ∃ (E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (B : Matrix (Fin 4) (Fin 4) ℂ),
      (∀ i j, i ≠ j → E i * E j + E j * E i = 0) ∧ B ∈ lorentz E ∧
        ¬ ∃! A : Matrix (Fin 4) (Fin 4) ℝ, Aᵀ * etaR + etaR * A = 0 ∧
          ∀ k, B * E k - E k * B = ∑ l, (A l k : ℂ) • E l := by
  refine ⟨zeroE, 0, zeroE_anti, Submodule.zero_mem _, ?_⟩
  refine extC_not_existsUnique
    (p := fun A : Matrix (Fin 4) (Fin 4) ℝ => Aᵀ * etaR + etaR * A = 0 ∧
      ∀ k, (0 : Matrix (Fin 4) (Fin 4) ℂ) * zeroE k - zeroE k * 0 = ∑ l, (A l k : ℂ) • zeroE l)
    (a := rotA) (b := 0) ⟨rotA_skew, fun k => ?_⟩ ⟨by simp, fun k => ?_⟩ rotA_ne
  · simp [zeroE]
  · simp [zeroE]

/-- The anticommutation cannot be deleted from 17. -/
theorem lorentz_action_needs_anticomm :
    ∃ (E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (B : Matrix (Fin 4) (Fin 4) ℂ),
      (∀ i, E i * E i = eta i • (1 : Matrix (Fin 4) (Fin 4) ℂ)) ∧ B ∈ lorentz E ∧
        ¬ ∃! A : Matrix (Fin 4) (Fin 4) ℝ, Aᵀ * etaR + etaR * A = 0 ∧
          ∀ k, B * E k - E k * B = ∑ l, (A l k : ℂ) • E l := by
  refine ⟨scalE, 0, scalE_sq, Submodule.zero_mem _, ?_⟩
  refine extC_not_existsUnique
    (p := fun A : Matrix (Fin 4) (Fin 4) ℝ => Aᵀ * etaR + etaR * A = 0 ∧
      ∀ k, (0 : Matrix (Fin 4) (Fin 4) ℂ) * scalE k - scalE k * 0 = ∑ l, (A l k : ℂ) • scalE l)
    (a := cycA) (b := 0) ⟨cycA_skew, fun k => ?_⟩ ⟨by simp, fun k => ?_⟩ cycA_ne
  · fin_cases k <;> simp [Fin.sum_univ_four, cycA, scalE]
  · simp

/-- The squares cannot be deleted from 18: no `B` at all realises the rotation. -/
theorem lorentz_action_surjective_needs_squares :
    ∃ (E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (A : Matrix (Fin 4) (Fin 4) ℝ),
      (∀ i j, i ≠ j → E i * E j + E j * E i = 0) ∧ Aᵀ * etaR + etaR * A = 0 ∧
        ¬ ∃! B : Matrix (Fin 4) (Fin 4) ℂ, B ∈ lorentz E ∧
          ∀ k, B * E k - E k * B = ∑ l, (A l k : ℂ) • E l := by
  refine ⟨oneE, rotA, oneE_anti, rotA_skew, ?_⟩
  rintro ⟨B, ⟨-, hB⟩, -⟩
  have h1 := hB 1
  have hs : ∑ l, ((rotA l 1 : ℝ) : ℂ) • oneE l = ((rotA 0 1 : ℝ) : ℂ) • oneE 0 :=
    Fintype.sum_eq_single 0 (fun l hl => by rw [oneE_ne hl, smul_zero])
  rw [hs, oneE_ne (i := 1) (by decide), mul_zero, zero_mul, sub_zero, oneE_zero] at h1
  have h00 := congrFun (congrFun h1 0) 0
  norm_num [rotA] at h00

/-- The anticommutation cannot be deleted from 18. -/
theorem lorentz_action_surjective_needs_anticomm :
    ∃ (E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (A : Matrix (Fin 4) (Fin 4) ℝ),
      (∀ i, E i * E i = eta i • (1 : Matrix (Fin 4) (Fin 4) ℂ)) ∧ Aᵀ * etaR + etaR * A = 0 ∧
        ¬ ∃! B : Matrix (Fin 4) (Fin 4) ℂ, B ∈ lorentz E ∧
          ∀ k, B * E k - E k * B = ∑ l, (A l k : ℂ) • E l := by
  refine ⟨scalE, rotA, scalE_sq, rotA_skew, ?_⟩
  rintro ⟨B, ⟨-, hB⟩, -⟩
  have h0 : B * 1 - 1 * B = ∑ l, ((rotA l 0 : ℝ) : ℂ) • scalE l := hB 0
  rw [mul_one, one_mul, sub_self, Fin.sum_univ_four] at h0
  have h00 := congrFun (congrFun h0 0) 0
  norm_num [rotA, scalE] at h00

/-! ## 5. Statements 25, 26, 27: the Clifford relations and the signature -/

theorem extC_zeroE_hx :
    (0 : Matrix (Fin 4) (Fin 4) ℂ) + ((1 : ℝ) : ℂ) • (I • omega zeroE) = 0 := by
  rw [zeroE_omega]
  simp

theorem extC_scalE_hx : scalE 0 * scalE 1 + ((1 : ℝ) : ℂ) • (I • omega scalE) = 0 := by
  rw [scalE_omega]
  show (1 : Matrix (Fin 4) (Fin 4) ℂ) * 1 +
    ((1 : ℝ) : ℂ) • (I • (I • (1 : Matrix (Fin 4) (Fin 4) ℂ))) = 0
  simp [smul_smul]

/-- The squares cannot be deleted from 25: the zero family, `δ = 1`. -/
theorem torus_lorentz_dilation_needs_squares :
    ∃ (E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (B : Matrix (Fin 4) (Fin 4) ℂ) (δ : ℝ)
      (x : ℝ × ℝ × ℂ), (∀ i j, i ≠ j → E i * E j + E j * E i = 0) ∧ B ∈ lorentz E ∧
        B + (δ : ℂ) • (I • omega E) = I • D x ∧
          ¬ (x.2.2.im = 2 * δ ∨ x.2.2.im = -(2 * δ)) := by
  refine ⟨zeroE, 0, 1, (0, 0, 0), zeroE_anti, Submodule.zero_mem _, ?_, ?_⟩
  · rw [extC_D_zero, smul_zero]
    exact extC_zeroE_hx
  · norm_num

/-- The anticommutation cannot be deleted from 25: scalar members, `δ = 1`. -/
theorem torus_lorentz_dilation_needs_anticomm :
    ∃ (E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (B : Matrix (Fin 4) (Fin 4) ℂ) (δ : ℝ)
      (x : ℝ × ℝ × ℂ), (∀ i, E i * E i = eta i • (1 : Matrix (Fin 4) (Fin 4) ℂ)) ∧
        B ∈ lorentz E ∧ B + (δ : ℂ) • (I • omega E) = I • D x ∧
          ¬ (x.2.2.im = 2 * δ ∨ x.2.2.im = -(2 * δ)) := by
  refine ⟨scalE, scalE 0 * scalE 1, 1, (0, 0, 0), scalE_sq,
    extB_mem_lorentz scalE (i := 0) (j := 1) (by decide), ?_, ?_⟩
  · rw [extC_D_zero, smul_zero]
    exact extC_scalE_hx
  · norm_num

/-- `hB` cannot be deleted from 25. -/
theorem torus_lorentz_dilation_needs_hB :
    ∃ (E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (B : Matrix (Fin 4) (Fin 4) ℂ) (δ : ℝ)
      (x : ℝ × ℝ × ℂ), IsCliffordFamily E ∧ B + (δ : ℂ) • (I • omega E) = I • D x ∧
        ¬ (x.2.2.im = 2 * δ ∨ x.2.2.im = -(2 * δ)) := by
  refine ⟨canE, I • D (0, 0, I), 0, (0, 0, I), extC_canE_family, ?_, ?_⟩
  · rw [Complex.ofReal_zero, zero_smul, add_zero]
  · norm_num

/-- The squares cannot be deleted from 27. -/
theorem time_generator_needs_squares :
    ∃ (E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (B : Matrix (Fin 4) (Fin 4) ℂ) (δ v : ℝ),
      (∀ i j, i ≠ j → E i * E j + E j * E i = 0) ∧ B ∈ lorentz E ∧
        B + (δ : ℂ) • (I • omega E) = I • D (0, 0, (v : ℂ) * I) ∧ ¬ (4 * δ ^ 2 = v ^ 2) := by
  refine ⟨zeroE, 0, 1, 0, zeroE_anti, Submodule.zero_mem _, ?_, ?_⟩
  · rw [extC_D_zero_v, smul_zero]
    exact extC_zeroE_hx
  · norm_num

/-- The anticommutation cannot be deleted from 27. -/
theorem time_generator_needs_anticomm :
    ∃ (E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (B : Matrix (Fin 4) (Fin 4) ℂ) (δ v : ℝ),
      (∀ i, E i * E i = eta i • (1 : Matrix (Fin 4) (Fin 4) ℂ)) ∧ B ∈ lorentz E ∧
        B + (δ : ℂ) • (I • omega E) = I • D (0, 0, (v : ℂ) * I) ∧ ¬ (4 * δ ^ 2 = v ^ 2) := by
  refine ⟨scalE, scalE 0 * scalE 1, 1, 0, scalE_sq,
    extB_mem_lorentz scalE (i := 0) (j := 1) (by decide), ?_, ?_⟩
  · rw [extC_D_zero_v, smul_zero]
    exact extC_scalE_hx
  · norm_num

/-- `hB` cannot be deleted from 27. -/
theorem time_generator_needs_hB :
    ∃ (E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (B : Matrix (Fin 4) (Fin 4) ℂ) (δ v : ℝ),
      IsCliffordFamily E ∧ B + (δ : ℂ) • (I • omega E) = I • D (0, 0, (v : ℂ) * I) ∧
        ¬ (4 * δ ^ 2 = v ^ 2) := by
  refine ⟨canE, I • D (0, 0, ((1 : ℝ) : ℂ) * I), 0, 1, extC_canE_family, ?_, ?_⟩
  · rw [Complex.ofReal_zero, zero_smul, add_zero]
  · norm_num

/-- The anticommutation cannot be deleted from 26. -/
theorem torus_lorentz_needs_anticomm :
    ∃ (E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (x : ℝ × ℝ × ℂ),
      (∀ i, E i * E i = eta i • (1 : Matrix (Fin 4) (Fin 4) ℂ)) ∧ I • D x ∈ lorentz E ∧
        ¬ ∃ t : ℝ, x = (t, t, -(t : ℂ)) := by
  refine ⟨scalE, (1, 1, 1), scalE_sq, ?_, ?_⟩
  · have e : I • D (1, 1, 1) = scalE 0 * scalE 3 := by
      rw [D_one_one_one]
      show I • (1 : Matrix (Fin 4) (Fin 4) ℂ) = 1 * (I • 1)
      rw [one_mul]
    rw [e]
    exact extB_mem_lorentz scalE (i := 0) (j := 3) (by decide)
  · rintro ⟨t, ht⟩
    have h1 : (1 : ℝ) = t := congrArg Prod.fst ht
    have h3 : (1 : ℂ) = -(t : ℂ) := congrArg (fun p : ℝ × ℝ × ℂ => p.2.2) ht
    rw [← h1] at h3
    norm_num at h3

/-! ### The signature `(+, +, +, +)` -/

def sigE0 : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0]

def sigE1 : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 0, -I; 0, 0, I, 0; 0, -I, 0, 0; I, 0, 0, 0]

def sigE2 : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, -1, 0, 0]

def sigE3 : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, -I, 0; 0, 0, 0, -I; I, 0, 0, 0; 0, I, 0, 0]

/-- Four pairwise anticommuting matrices with squares `+1, +1, +1, +1`. -/
def sigE : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ := ![sigE0, sigE1, sigE2, sigE3]

theorem sigE0_sq : sigE0 * sigE0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigE0, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply, Complex.ext_iff] <;>
    norm_num

theorem sigE1_sq : sigE1 * sigE1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigE1, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply, Complex.ext_iff] <;>
    norm_num

theorem sigE2_sq : sigE2 * sigE2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigE2, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply, Complex.ext_iff] <;>
    norm_num

theorem sigE3_sq : sigE3 * sigE3 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigE3, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply, Complex.ext_iff] <;>
    norm_num

theorem sigE_01 : sigE0 * sigE1 + sigE1 * sigE0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigE0, sigE1, Matrix.mul_apply, Fin.sum_univ_four, Complex.ext_iff] <;>
    norm_num

theorem sigE_02 : sigE0 * sigE2 + sigE2 * sigE0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigE0, sigE2, Matrix.mul_apply, Fin.sum_univ_four, Complex.ext_iff] <;>
    norm_num

theorem sigE_03 : sigE0 * sigE3 + sigE3 * sigE0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigE0, sigE3, Matrix.mul_apply, Fin.sum_univ_four, Complex.ext_iff] <;>
    norm_num

theorem sigE_12 : sigE1 * sigE2 + sigE2 * sigE1 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigE1, sigE2, Matrix.mul_apply, Fin.sum_univ_four, Complex.ext_iff] <;>
    norm_num

theorem sigE_13 : sigE1 * sigE3 + sigE3 * sigE1 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigE1, sigE3, Matrix.mul_apply, Fin.sum_univ_four, Complex.ext_iff] <;>
    norm_num

theorem sigE_23 : sigE2 * sigE3 + sigE3 * sigE2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigE2, sigE3, Matrix.mul_apply, Fin.sum_univ_four, Complex.ext_iff] <;>
    norm_num

theorem sigE_sq : ∀ i, sigE i * sigE i = 1 := by
  intro i
  fin_cases i
  · exact sigE0_sq
  · exact sigE1_sq
  · exact sigE2_sq
  · exact sigE3_sq

theorem sigE_anti : ∀ i j, i ≠ j → sigE i * sigE j + sigE j * sigE i = 0 := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact sigE_01
  · exact sigE_02
  · exact sigE_03
  · exact (add_comm _ _).trans sigE_01
  · exact absurd rfl hij
  · exact sigE_12
  · exact sigE_13
  · exact (add_comm _ _).trans sigE_02
  · exact (add_comm _ _).trans sigE_12
  · exact absurd rfl hij
  · exact sigE_23
  · exact (add_comm _ _).trans sigE_03
  · exact (add_comm _ _).trans sigE_13
  · exact (add_comm _ _).trans sigE_23
  · exact absurd rfl hij

theorem sigE_torus : sigE0 * sigE1 + sigE2 * sigE3 = I • D (2, -2, 0) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigE0, sigE1, sigE2, sigE3, D, dvec, Matrix.diagonal, Matrix.mul_apply,
      Fin.sum_univ_four, Complex.ext_iff] <;>
    norm_num

theorem sigE_torus_mem : I • D (2, -2, 0) ∈ lorentz sigE := by
  rw [← sigE_torus]
  exact Submodule.add_mem _ (extB_mem_lorentz sigE (i := 0) (j := 1) (by decide))
    (extB_mem_lorentz sigE (i := 2) (j := 3) (by decide))

/-- **The signature matters in 26.**  For four pairwise anticommuting matrices with squares
`+1, +1, +1, +1` the torus element `I • D (2, -2, 0)` lies in the span of the six products, and
`(2, -2, 0)` is not of the form `(t, t, -t)`. -/
theorem torus_lorentz_needs_signature :
    ∃ E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ, (∀ i, E i * E i = 1) ∧
      (∀ i j, i ≠ j → E i * E j + E j * E i = 0) ∧
        ∃ x : ℝ × ℝ × ℂ, I • D x ∈ lorentz E ∧ ¬ ∃ t : ℝ, x = (t, t, -(t : ℂ)) := by
  refine ⟨sigE, sigE_sq, sigE_anti, (2, -2, 0), sigE_torus_mem, ?_⟩
  rintro ⟨t, ht⟩
  have h1 : (2 : ℝ) = t := congrArg Prod.fst ht
  have h2 : (-2 : ℝ) = t := congrArg (fun p : ℝ × ℝ × ℂ => p.2.1) ht
  linarith

/-- The signature matters in 25: the same data with `δ = 0`. -/
theorem torus_lorentz_dilation_needs_signature :
    ∃ (E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (B : Matrix (Fin 4) (Fin 4) ℂ) (δ : ℝ)
      (x : ℝ × ℝ × ℂ), (∀ i, E i * E i = 1) ∧ (∀ i j, i ≠ j → E i * E j + E j * E i = 0) ∧
        B ∈ lorentz E ∧ B + (δ : ℂ) • (I • omega E) = I • D x ∧ x.1 ≠ x.2.1 := by
  refine ⟨sigE, I • D (2, -2, 0), 0, (2, -2, 0), sigE_sq, sigE_anti, sigE_torus_mem, ?_, ?_⟩
  · rw [Complex.ofReal_zero, zero_smul, add_zero]
  · show (2 : ℝ) ≠ -2
    norm_num

/-! ## 6. Statement 25: both signs occur; 28, 29, 31: the value of `δ` -/

/-- The family with its first two members exchanged: the same span of products, the opposite
fourfold product. -/
def extC_sw (E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ :=
  ![E 1, E 0, E 2, E 3]

theorem extC_sw_cliffordFor {G : Matrix (Fin 4) (Fin 4) ℂ}
    {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFor G E) :
    IsCliffordFor G (extC_sw E) := by
  obtain ⟨hsa, hsq, hac⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hsa 1
    · exact hsa 0
    · exact hsa 2
    · exact hsa 3
  · intro i
    fin_cases i
    · show E 1 * E 1 = eta 0 • (1 : Matrix (Fin 4) (Fin 4) ℂ)
      rw [hsq 1, eta_one, eta_zero]
    · show E 0 * E 0 = eta 1 • (1 : Matrix (Fin 4) (Fin 4) ℂ)
      rw [hsq 0, eta_one, eta_zero]
    · exact hsq 2
    · exact hsq 3
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hac 1 0 (by decide)
    · exact hac 1 2 (by decide)
    · exact hac 1 3 (by decide)
    · exact hac 0 1 (by decide)
    · exact absurd rfl hij
    · exact hac 0 2 (by decide)
    · exact hac 0 3 (by decide)
    · exact hac 2 1 (by decide)
    · exact hac 2 0 (by decide)
    · exact absurd rfl hij
    · exact hac 2 3 (by decide)
    · exact hac 3 1 (by decide)
    · exact hac 3 0 (by decide)
    · exact hac 3 2 (by decide)
    · exact absurd rfl hij

theorem extC_sw_omega {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    (h10 : E 1 * E 0 = -(E 0 * E 1)) : omega (extC_sw E) = -omega E := by
  show E 1 * E 0 * E 2 * E 3 = -(E 0 * E 1 * E 2 * E 3)
  rw [h10, neg_mul, neg_mul]

theorem extC_sw_lorentz_le {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    (h10 : E 1 * E 0 = -(E 0 * E 1)) : lorentz E ≤ lorentz (extC_sw E) := by
  have key : ∀ i j : Fin 4, i < j → (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨
      (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by decide
  refine Submodule.span_le.mpr ?_
  rintro M ⟨i, j, hij, rfl⟩
  show E i * E j ∈ lorentz (extC_sw E)
  rcases key i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩
  · have e : E 0 * E 1 = (-1 : ℝ) • (extC_sw E 0 * extC_sw E 1) := by
      show E 0 * E 1 = (-1 : ℝ) • (E 1 * E 0)
      rw [h10, neg_smul, one_smul, neg_neg]
    rw [e]
    exact Submodule.smul_mem _ _ (extB_mem_lorentz (extC_sw E) (i := 0) (j := 1) (by decide))
  · exact extB_mem_lorentz (extC_sw E) (i := 1) (j := 2) (by decide)
  · exact extB_mem_lorentz (extC_sw E) (i := 1) (j := 3) (by decide)
  · exact extB_mem_lorentz (extC_sw E) (i := 0) (j := 2) (by decide)
  · exact extB_mem_lorentz (extC_sw E) (i := 0) (j := 3) (by decide)
  · exact extB_mem_lorentz (extC_sw E) (i := 2) (j := 3) (by decide)

/-- Exchanging two members changes the sign of `δ` and nothing else. -/
theorem extC_flip_eq {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} {B : Matrix (Fin 4) (Fin 4) ℂ}
    {δ : ℝ} {x : ℝ × ℝ × ℂ} (h10 : E 1 * E 0 = -(E 0 * E 1))
    (hx : B + (δ : ℂ) • (I • omega E) = I • D x) :
    B + ((-δ : ℝ) : ℂ) • (I • omega (extC_sw E)) = I • D x := by
  simp only [extC_sw_omega h10, smul_neg, Complex.ofReal_neg, neg_smul, neg_neg]
  exact hx

/-- **Both signs of the disjunction in 25 occur**, for Clifford sets of one and the same form, with
`δ ≠ 0`: the disjunction cannot be sharpened to one sign. -/
theorem torus_lorentz_dilation_both_signs :
    (∃ (E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (B : Matrix (Fin 4) (Fin 4) ℂ) (δ : ℝ)
        (x : ℝ × ℝ × ℂ), IsCliffordFor (twisted 1 (-1) 1) E ∧ B ∈ lorentz E ∧
          B + (δ : ℂ) • (I • omega E) = I • D x ∧ δ ≠ 0 ∧ x.2.2.im = 2 * δ) ∧
    (∃ (E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (B : Matrix (Fin 4) (Fin 4) ℂ) (δ : ℝ)
        (x : ℝ × ℝ × ℂ), IsCliffordFor (twisted 1 (-1) 1) E ∧ B ∈ lorentz E ∧
          B + (δ : ℂ) • (I • omega E) = I • D x ∧ δ ≠ 0 ∧ x.2.2.im = -(2 * δ)) := by
  refine ⟨⟨extC_sw canE, (-1 / 2 : ℝ) • (canE2 * canE3), -(-1 / 2), (0, 0, I),
      extC_sw_cliffordFor canE_clifford, extC_sw_lorentz_le extC_canE_10 extC_canB_mem,
      extC_flip_eq extC_canE_10 extC_canB_hx, by norm_num, ?_⟩,
    ⟨canE, (-1 / 2 : ℝ) • (canE2 * canE3), -1 / 2, (0, 0, I), canE_clifford, extC_canB_mem,
      extC_canB_hx, by norm_num, ?_⟩⟩
  · show Complex.I.im = 2 * (-(-1 / 2) : ℝ)
    norm_num
  · show Complex.I.im = -(2 * (-1 / 2 : ℝ))
    norm_num

/-- Non-vacuity of 25 with `δ ≠ 0`. -/
theorem torus_lorentz_dilation_hyps_inhabited :
    ∃ (E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (B : Matrix (Fin 4) (Fin 4) ℂ) (δ : ℝ)
      (x : ℝ × ℝ × ℂ), IsCliffordFamily E ∧ B ∈ lorentz E ∧ δ ≠ 0 ∧
        B + (δ : ℂ) • (I • omega E) = I • D x :=
  ⟨canE, (-1 / 2 : ℝ) • (canE2 * canE3), -1 / 2, (0, 0, I), extC_canE_family, extC_canB_mem,
    by norm_num, extC_canB_hx⟩

/-- Non-vacuity of 27 with `δ ≠ 0`, `v ≠ 0`. -/
theorem time_generator_hyps_inhabited :
    ∃ (E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (B : Matrix (Fin 4) (Fin 4) ℂ) (δ v : ℝ),
      IsCliffordFamily E ∧ B ∈ lorentz E ∧ δ ≠ 0 ∧ v ≠ 0 ∧
        B + (δ : ℂ) • (I • omega E) = I • D (0, 0, (v : ℂ) * I) := by
  refine ⟨canE, (-1 / 2 : ℝ) • (canE2 * canE3), -1 / 2, 1, extC_canE_family, extC_canB_mem,
    by norm_num, one_ne_zero, ?_⟩
  rw [Complex.ofReal_one, one_mul]
  exact extC_canB_hx

/-- Non-vacuity of 26 with `x ≠ 0`. -/
theorem torus_lorentz_hyps_inhabited :
    ∃ (E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (x : ℝ × ℝ × ℂ),
      IsCliffordFamily E ∧ I • D x ∈ lorentz E ∧ x.1 ≠ 0 := by
  refine ⟨canE, (1, 1, -1), extC_canE_family, ?_, one_ne_zero⟩
  rw [← extB_can01]
  exact extB_mem_lorentz canE (i := 0) (j := 1) (by decide)

/-- In the situation of 28, 29 and 31 the number `δ` is `1/2` or `-1/2`. -/
theorem aligned_delta_eq {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E)
    {B : Matrix (Fin 4) (Fin 4) ℂ} (hB : B ∈ lorentz E) {δ : ℝ}
    (hx : B + (δ : ℂ) • (I • omega E) = I • D (0, 0, I)) : δ = 1 / 2 ∨ δ = -(1 / 2) := by
  have h4 : 4 * δ ^ 2 = (1 : ℝ) ^ 2 :=
    (time_generator_aux h hB (δ := δ) (v := 1) (by rw [Complex.ofReal_one, one_mul]; exact hx)).1
  have h5 : (δ - 1 / 2) * (δ + 1 / 2) = 0 := by linear_combination h4 / 4
  rcases mul_eq_zero.mp h5 with h6 | h6
  · left
    linarith
  · right
    linarith

/-- **Statement 29**: both `δ = 1/2` and `δ = -1/2` are attained (by Clifford sets differing
in the order of two members). -/
theorem exists_aligned_both_delta_aux {g₀ g₁ : ℝ} {g : ℂ} (hg : g ≠ 0) (h : g₀ * g₁ < 0) :
    (∃ E, IsCliffordFor (twisted g₀ g₁ g) E ∧ I • D (1, 1, -1) ∈ lorentz E ∧
      ∃ B ∈ lorentz E, B + ((1 / 2 : ℝ) : ℂ) • (I • omega E) = I • D (0, 0, I)) ∧
    (∃ E, IsCliffordFor (twisted g₀ g₁ g) E ∧ I • D (1, 1, -1) ∈ lorentz E ∧
      ∃ B ∈ lorentz E, B + ((-(1 / 2) : ℝ) : ℂ) • (I • omega E) = I • D (0, 0, I)) := by
  obtain ⟨E, hE, h1, B, hB, δ, hδ⟩ := exists_aligned hg h
  have hf : IsCliffordFamily E := hE.2
  have h10 : E 1 * E 0 = -(E 0 * E 1) := eq_neg_of_add_eq_zero_left (hE.2.2 1 0 (by decide))
  have hflip := extC_flip_eq h10 hδ
  rcases aligned_delta_eq hf hB hδ with rfl | rfl
  · exact ⟨⟨E, hE, h1, B, hB, hδ⟩,
      ⟨extC_sw E, extC_sw_cliffordFor hE, extC_sw_lorentz_le h10 h1, B,
        extC_sw_lorentz_le h10 hB, hflip⟩⟩
  · rw [neg_neg] at hflip
    exact ⟨⟨extC_sw E, extC_sw_cliffordFor hE, extC_sw_lorentz_le h10 h1, B,
        extC_sw_lorentz_le h10 hB, hflip⟩,
      ⟨E, hE, h1, B, hB, hδ⟩⟩

/-- Statement 28: the condition `g₀ * g₁ < 0` is necessary as well as sufficient. -/
theorem exists_aligned_iff_aux {g₀ g₁ : ℝ} {g : ℂ} (hg : g ≠ 0) :
    (∃ E, IsCliffordFor (twisted g₀ g₁ g) E ∧ I • D (1, 1, -1) ∈ lorentz E ∧
      ∃ B ∈ lorentz E, ∃ δ : ℝ, B + (δ : ℂ) • (I • omega E) = I • D (0, 0, I)) ↔
      g₀ * g₁ < 0 := by
  constructor
  · rintro ⟨E, hE, -⟩
    exact (exists_clifford_iff_of_g g₀ g₁ g hg).mp ⟨E, hE⟩
  · exact exists_aligned hg

/-- `hg` cannot be deleted from 28: `g = 0`. -/
theorem exists_aligned_needs_hg :
    ¬ ∃ E, IsCliffordFor (twisted 1 (-1) 0) E ∧ I • D (1, 1, -1) ∈ lorentz E ∧
      ∃ B ∈ lorentz E, ∃ δ : ℝ, B + (δ : ℂ) • (I • omega E) = I • D (0, 0, I) := by
  rintro ⟨E, hE, -⟩
  exact exists_clifford_iff_needs_hg ⟨fun _ => by norm_num, fun _ => ⟨E, hE⟩⟩

/-- The sign condition cannot be deleted from `exists_aligned`: `twisted 1 1 1`. -/
theorem exists_aligned_needs_h :
    ¬ ∃ E, IsCliffordFor (twisted 1 1 1) E ∧ I • D (1, 1, -1) ∈ lorentz E ∧
      ∃ B ∈ lorentz E, ∃ δ : ℝ, B + (δ : ℂ) • (I • omega E) = I • D (0, 0, I) := by
  rintro ⟨E, hE, -⟩
  exact not_clifford_untwisted_aux ⟨E, hE⟩

/-- 31 uses of `hz` only that `z ≠ 0`. -/
theorem quartic_aligned_of_ne_zero {r₀ r₁ : ℝ} (h₀ : r₀ ^ 4 = r₀ + 1) (h₁ : r₁ ^ 4 = r₁ + 1)
    (hne : r₀ ≠ r₁) {z : ℂ} (hz : z ≠ 0) :
    ∃ E, IsCliffordFor (twisted r₀ r₁ z) E ∧ I • D (1, 1, -1) ∈ lorentz E ∧
      ∃ B ∈ lorentz E, ∃ δ : ℝ, B + (δ : ℂ) • (I • omega E) = I • D (0, 0, I) :=
  exists_aligned hz (quartic_roots_mul_neg h₀ h₁ hne)

/-- Statement 31 for an arbitrary nonzero complex entry in place of a root. -/
theorem quartic_aligned_both_delta {r₀ r₁ : ℝ} (h₀ : r₀ ^ 4 = r₀ + 1) (h₁ : r₁ ^ 4 = r₁ + 1)
    (hne : r₀ ≠ r₁) {z : ℂ} (hz : z ≠ 0) :
    (∃ E, IsCliffordFor (twisted r₀ r₁ z) E ∧ I • D (1, 1, -1) ∈ lorentz E ∧
      ∃ B ∈ lorentz E, B + ((1 / 2 : ℝ) : ℂ) • (I • omega E) = I • D (0, 0, I)) ∧
    (∃ E, IsCliffordFor (twisted r₀ r₁ z) E ∧ I • D (1, 1, -1) ∈ lorentz E ∧
      ∃ B ∈ lorentz E, B + ((-(1 / 2) : ℝ) : ℂ) • (I • omega E) = I • D (0, 0, I)) :=
  exists_aligned_both_delta_aux hz (quartic_roots_mul_neg h₀ h₁ hne)

/-- `hne` cannot be deleted from 31: with `r₀ = r₁` there is no Clifford set at all. -/
theorem quartic_aligned_needs_hne :
    ∃ (r : ℝ) (z : ℂ), r ^ 4 = r + 1 ∧ z ^ 4 = z + 1 ∧
      ¬ ∃ E, IsCliffordFor (twisted r r z) E ∧ I • D (1, 1, -1) ∈ lorentz E ∧
        ∃ B ∈ lorentz E, ∃ δ : ℝ, B + (δ : ℂ) • (I • omega E) = I • D (0, 0, I) := by
  obtain ⟨_, r, _, hr, _, _⟩ := quartic_real_roots
  obtain ⟨z, hz, _⟩ := quartic_nonreal_root
  have hz0 : z ≠ 0 := by
    rintro rfl
    norm_num at hz
  refine ⟨r, z, hr, hz, ?_⟩
  rintro ⟨E, hE, -⟩
  have h := (exists_clifford_iff_of_g r r z hz0).mp ⟨E, hE⟩
  nlinarith [mul_self_nonneg r]

/-- `hz` cannot be deleted from 31 altogether: `z = 0`. -/
theorem quartic_aligned_needs_hz :
    ∃ r₀ r₁ : ℝ, r₀ ^ 4 = r₀ + 1 ∧ r₁ ^ 4 = r₁ + 1 ∧ r₀ ≠ r₁ ∧
      ¬ ∃ E, IsCliffordFor (twisted r₀ r₁ 0) E ∧ I • D (1, 1, -1) ∈ lorentz E ∧
        ∃ B ∈ lorentz E, ∃ δ : ℝ, B + (δ : ℂ) • (I • omega E) = I • D (0, 0, I) := by
  obtain ⟨r₀, r₁, h₀, h₁, hne, hno⟩ := quartic_tick_clifford_needs_hg
  exact ⟨r₀, r₁, h₀, h₁, hne, fun ⟨E, hE, _⟩ => hno ⟨E, hE⟩⟩

/-- `h₀` (symmetrically `h₁`) cannot be deleted from 31. -/
theorem quartic_aligned_needs_h₀ :
    ∃ (r₀ r₁ : ℝ) (z : ℂ), r₁ ^ 4 = r₁ + 1 ∧ r₀ ≠ r₁ ∧ z ^ 4 = z + 1 ∧
      ¬ ∃ E, IsCliffordFor (twisted r₀ r₁ z) E ∧ I • D (1, 1, -1) ∈ lorentz E ∧
        ∃ B ∈ lorentz E, ∃ δ : ℝ, B + (δ : ℂ) • (I • omega E) = I • D (0, 0, I) := by
  obtain ⟨_, r, _, hr, _, p⟩ := quartic_real_roots
  obtain ⟨z, hz, _⟩ := quartic_nonreal_root
  have hz0 : z ≠ 0 := by
    rintro rfl
    norm_num at hz
  have h1r : (1 : ℝ) ≠ r := by
    intro h1
    rw [← h1] at hr
    norm_num at hr
  refine ⟨1, r, z, hr, h1r, hz, ?_⟩
  rintro ⟨E, hE, -⟩
  have h := (exists_clifford_iff_of_g 1 r z hz0).mp ⟨E, hE⟩
  linarith

/-! ## 7. Statements 23, 24, 30 -/

/-- **Statement 24**: the two conditions are necessary and sufficient (the self-adjoint form of
statement 23). -/
theorem selfAdjoint_inter_iff_sharp_aux (a₀ a₁ b₀ b₁ : ℝ) (a b : ℂ) :
    (∀ X : Matrix (Fin 4) (Fin 4) ℂ,
      (IsSelfAdjointFor (twisted a₀ a₁ a) X ∧ IsSelfAdjointFor (twisted b₀ b₁ b) X) ↔
        ∃ x : ℝ × ℝ × ℂ, X = D x) ↔
      (a₀ * b₁ ≠ a₁ * b₀ ∧ (b * star a).im ≠ 0) := by
  constructor
  · intro hall
    refine (skew_inter_iff_sharp_aux a₀ a₁ b₀ b₁ a b).mp (fun X => ?_)
    have e : I • ((-I) • X) = X := by
      rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
    constructor
    · rintro ⟨hA, hB⟩
      have hA' : IsSkewFor (twisted a₀ a₁ a) (I • ((-I) • X)) := by
        rw [e]
        exact hA
      have hB' : IsSkewFor (twisted b₀ b₁ b) (I • ((-I) • X)) := by
        rw [e]
        exact hB
      obtain ⟨x, hx⟩ := (hall ((-I) • X)).mp
        ⟨(skewI_iff ((-I) • X) (twisted a₀ a₁ a)).mp hA',
          (skewI_iff ((-I) • X) (twisted b₀ b₁ b)).mp hB'⟩
      refine ⟨x, ?_⟩
      rw [← hx, e]
    · rintro ⟨x, rfl⟩
      obtain ⟨hA, hB⟩ := (hall (D x)).mpr ⟨x, rfl⟩
      exact ⟨(skewI_iff (D x) (twisted a₀ a₁ a)).mpr hA,
        (skewI_iff (D x) (twisted b₀ b₁ b)).mpr hB⟩
  · rintro ⟨h1, h2⟩ X
    exact selfAdjoint_inter_iff h1 h2 X

/-- Non-vacuity of 23 and 24. -/
theorem skew_inter_hyps_inhabited :
    ∃ (a₀ a₁ b₀ b₁ : ℝ) (a b : ℂ), a₀ * b₁ ≠ a₁ * b₀ ∧ (b * star a).im ≠ 0 :=
  ⟨1, -1, 1, 1, 1, I, by norm_num, by simp⟩

/-- `hg` cannot be deleted from 30: `diag(1, -1, 0, 0)` has opposite signs at the real places and
no Clifford map. -/
theorem exists_clifford_map_iff_needs_hg :
    ¬ ((∃ γ : (ℝ × ℝ × ℂ) →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℂ,
      (∀ x, IsSelfAdjointFor (twisted 1 (-1) 0) (γ x)) ∧
        ∀ x, γ x * γ x =
          ((x.1 ^ 2 + x.2.1 ^ 2 + 2 * (x.2.2 ^ 2).re : ℝ) : ℂ) •
            (1 : Matrix (Fin 4) (Fin 4) ℂ)) ↔
      (1 : ℝ) * (-1) < 0) := by
  intro h
  obtain ⟨γ, hsa, hq⟩ := h.mpr (by norm_num)
  exact exists_clifford_iff_needs_hg
    ⟨fun _ => by norm_num, fun _ => extB_clifford_of_map γ hsa hq⟩

/-- The first condition of 23 cannot be deleted from `skew_inter_iff`. -/
theorem skew_inter_iff_needs_hreal :
    ∃ (a₀ a₁ b₀ b₁ : ℝ) (a b : ℂ), (b * star a).im ≠ 0 ∧
      ¬ ∀ X : Matrix (Fin 4) (Fin 4) ℂ,
        (IsSkewFor (twisted a₀ a₁ a) X ∧ IsSkewFor (twisted b₀ b₁ b) X) ↔
          ∃ x : ℝ × ℝ × ℂ, X = I • D x :=
  ⟨1, 1, 1, 1, 1, I, by simp,
    fun hall => ((skew_inter_iff_sharp_aux 1 1 1 1 1 I).mp hall).1 rfl⟩

/-- The second condition of 23 cannot be deleted from `skew_inter_iff`. -/
theorem skew_inter_iff_needs_hcomplex :
    ∃ (a₀ a₁ b₀ b₁ : ℝ) (a b : ℂ), a₀ * b₁ ≠ a₁ * b₀ ∧
      ¬ ∀ X : Matrix (Fin 4) (Fin 4) ℂ,
        (IsSkewFor (twisted a₀ a₁ a) X ∧ IsSkewFor (twisted b₀ b₁ b) X) ↔
          ∃ x : ℝ × ℝ × ℂ, X = I • D x :=
  ⟨1, -1, 1, 1, 1, 1, by norm_num,
    fun hall => ((skew_inter_iff_sharp_aux 1 (-1) 1 1 1 1).mp hall).2 (by simp)⟩

/-- The first condition of 24 cannot be deleted from `selfAdjoint_inter_iff`. -/
theorem selfAdjoint_inter_iff_needs_hreal :
    ∃ (a₀ a₁ b₀ b₁ : ℝ) (a b : ℂ), (b * star a).im ≠ 0 ∧
      ¬ ∀ X : Matrix (Fin 4) (Fin 4) ℂ,
        (IsSelfAdjointFor (twisted a₀ a₁ a) X ∧ IsSelfAdjointFor (twisted b₀ b₁ b) X) ↔
          ∃ x : ℝ × ℝ × ℂ, X = D x :=
  ⟨1, 1, 1, 1, 1, I, by simp,
    fun hall => ((selfAdjoint_inter_iff_sharp_aux 1 1 1 1 1 I).mp hall).1 rfl⟩

/-- The second condition of 24 cannot be deleted from `selfAdjoint_inter_iff`. -/
theorem selfAdjoint_inter_iff_needs_hcomplex :
    ∃ (a₀ a₁ b₀ b₁ : ℝ) (a b : ℂ), a₀ * b₁ ≠ a₁ * b₀ ∧
      ¬ ∀ X : Matrix (Fin 4) (Fin 4) ℂ,
        (IsSelfAdjointFor (twisted a₀ a₁ a) X ∧ IsSelfAdjointFor (twisted b₀ b₁ b) X) ↔
          ∃ x : ℝ × ℝ × ℂ, X = D x :=
  ⟨1, -1, 1, 1, 1, 1, by norm_num,
    fun hall => ((selfAdjoint_inter_iff_sharp_aux 1 (-1) 1 1 1 1).mp hall).2 (by simp)⟩

/-! ## 8. Statement 18: `hA`; statement 19: the two halves of `IsCliffordFamily` -/

/-- `hA` cannot be deleted from 18: the identity matrix is not realised. -/
theorem lorentz_action_surjective_needs_hA :
    ∃ (E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (A : Matrix (Fin 4) (Fin 4) ℝ),
      IsCliffordFamily E ∧
        ¬ ∃! B : Matrix (Fin 4) (Fin 4) ℂ, B ∈ lorentz E ∧
          ∀ k, B * E k - E k * B = ∑ l, (A l k : ℂ) • E l := by
  refine ⟨canE, 1, extC_canE_family, ?_⟩
  rintro ⟨B, ⟨hBm, hB⟩, -⟩
  obtain ⟨A', ⟨hA', hA'k⟩, -⟩ := lorentz_action_aux extC_canE_family hBm
  have h0 : ∑ l, ((A' l 0 : ℂ) - ((1 : Matrix (Fin 4) (Fin 4) ℝ) l 0 : ℂ)) • canE l = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [← hA'k 0, ← hB 0, sub_self]
  have h1 : ((A' 0 0 : ℝ) : ℂ) - (((1 : Matrix (Fin 4) (Fin 4) ℝ) 0 0 : ℝ) : ℂ) = 0 :=
    gen_indep extC_canE_family _ h0 0
  have h2 : ((A' 0 0 : ℝ) : ℂ) = (((1 : Matrix (Fin 4) (Fin 4) ℝ) 0 0 : ℝ) : ℂ) :=
    sub_eq_zero.mp h1
  have h3 : A' 0 0 = (1 : Matrix (Fin 4) (Fin 4) ℝ) 0 0 := by exact_mod_cast h2
  rw [Matrix.one_apply_eq, (etaR_rel hA').1] at h3
  exact zero_ne_one h3

/-- `canE 0` twice: the squares are `eta i`, the first two members commute. -/
def dupE : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ := fun i => if i = 1 then canE 0 else canE i

theorem dupE_0 : dupE 0 = canE 0 := ite_eq_right (by decide)
theorem dupE_1 : dupE 1 = canE 0 := ite_eq_left rfl
theorem dupE_2 : dupE 2 = canE 2 := ite_eq_right (by decide)
theorem dupE_3 : dupE 3 = canE 3 := ite_eq_right (by decide)

theorem dupE_sq : ∀ i, dupE i * dupE i = eta i • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have hc : IsCliffordFamily canE := extC_canE_family
  intro i
  fin_cases i
  · show dupE 0 * dupE 0 = eta 0 • (1 : Matrix (Fin 4) (Fin 4) ℂ)
    rw [dupE_0]
    exact hc.1 0
  · show dupE 1 * dupE 1 = eta 1 • (1 : Matrix (Fin 4) (Fin 4) ℂ)
    rw [dupE_1, hc.1 0, eta_zero, eta_one]
  · show dupE 2 * dupE 2 = eta 2 • (1 : Matrix (Fin 4) (Fin 4) ℂ)
    rw [dupE_2]
    exact hc.1 2
  · show dupE 3 * dupE 3 = eta 3 • (1 : Matrix (Fin 4) (Fin 4) ℂ)
    rw [dupE_3]
    exact hc.1 3

/-- The trace against `canE 0` vanishes on the span of the ten products of `dupE`. -/
theorem extC_dupE_functional : ∀ M ∈ ten dupE, (canE 0 * M).trace = 0 := by
  have hc : IsCliffordFamily canE := extC_canE_family
  have t0 : (canE 0).trace = 0 := by
    have h := trace_cprod_aux hc (S := {0}) (by decide)
    rwa [cp_0] at h
  have t2 : (canE 2).trace = 0 := by
    have h := trace_cprod_aux hc (S := {2}) (by decide)
    rwa [cp_2] at h
  have t3 : (canE 3).trace = 0 := by
    have h := trace_cprod_aux hc (S := {3}) (by decide)
    rwa [cp_3] at h
  have t02 : (canE 0 * canE 2).trace = 0 := by
    have h := trace_cprod_aux hc (S := {0, 2}) (by decide)
    rwa [cp_02] at h
  have t03 : (canE 0 * canE 3).trace = 0 := by
    have h := trace_cprod_aux hc (S := {0, 3}) (by decide)
    rwa [cp_03] at h
  have t23 : (canE 2 * canE 3).trace = 0 := by
    have h := trace_cprod_aux hc (S := {2, 3}) (by decide)
    rwa [cp_23] at h
  have t023 : (canE 0 * (canE 2 * canE 3)).trace = 0 := by
    have h := trace_cprod_aux hc (S := {0, 2, 3}) (by decide)
    rwa [cp_023, mul_assoc] at h
  intro M hM
  unfold ten at hM
  induction hM using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨S, hS, rfl⟩ := hx
    rcases two_three_cases S hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [cp_01, cp_02, cp_03, cp_12, cp_13, cp_23, cp_012, cp_013, cp_023, cp_123,
        dupE_0, dupE_1, dupE_2, dupE_3, mul_assoc, cf_q0' hc] <;>
      first
        | exact t0
        | exact t2
        | exact t3
        | exact t02
        | exact t03
        | exact t23
        | exact t023
  | zero => rw [mul_zero, Matrix.trace_zero]
  | add x y _ _ ihx ihy => rw [mul_add, Matrix.trace_add, ihx, ihy, add_zero]
  | smul r x _ ih => rw [mul_smul_comm, Matrix.trace_smul, ih, smul_zero]

/-- The anticommutation cannot be deleted from 19: with a repeated member the bracket of two of
the ten products is `2 • canE 0`, which is not in their span. -/
theorem ten_bracket_needs_anticomm :
    ∃ (E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (X Y : Matrix (Fin 4) (Fin 4) ℂ),
      (∀ i, E i * E i = eta i • (1 : Matrix (Fin 4) (Fin 4) ℂ)) ∧ X ∈ ten E ∧ Y ∈ ten E ∧
        X * Y - Y * X ∉ ten E := by
  have hc : IsCliffordFamily canE := extC_canE_family
  refine ⟨dupE, cprod dupE {0, 2}, cprod dupE {0, 1, 2}, dupE_sq, ten_gen_mem dupE (by decide),
    ten_gen_mem dupE (by decide), fun hmem => ?_⟩
  have h := extC_dupE_functional _ hmem
  have eX : cprod dupE {0, 2} = canE 0 * canE 2 := by rw [cp_02, dupE_0, dupE_2]
  have eY : cprod dupE {0, 1, 2} = canE 2 := by
    rw [cp_012, dupE_0, dupE_1, dupE_2, cf_q0 hc, one_mul]
  have e1 : canE 0 * canE 2 * canE 2 = canE 0 := by rw [mul_assoc, cf_q2 hc, mul_one]
  have e2 : canE 2 * (canE 0 * canE 2) = -canE 0 := by rw [cf_a20' hc, cf_q2 hc, mul_one]
  rw [eX, eY, e1, e2, sub_neg_eq_add, mul_add, cf_q0 hc, Matrix.trace_add, tr_one] at h
  norm_num at h

/-- Rescaling the last member rescales the products that contain it. -/
theorem extC_cprod_scale3 (E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (s : ℂ) (S : Finset (Fin 4)) :
    cprod ![E 0, E 1, E 2, s • E 3] S = (if (3 : Fin 4) ∈ S then s else 1) • cprod E S := by
  unfold cprod
  by_cases h3 : (3 : Fin 4) ∈ S
  · simp [h3, mul_smul_comm]
  · simp [h3]

theorem extC_scale3_anti {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    (hac : ∀ i j, i ≠ j → E i * E j + E j * E i = 0) (s : ℂ) :
    ∀ i j, i ≠ j → (![E 0, E 1, E 2, s • E 3] : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) i *
      (![E 0, E 1, E 2, s • E 3] : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) j +
        (![E 0, E 1, E 2, s • E 3] : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) j *
          (![E 0, E 1, E 2, s • E 3] : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) i = 0 := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact hac 0 1 (by decide)
  · exact hac 0 2 (by decide)
  · show E 0 * (s • E 3) + s • E 3 * E 0 = 0
    rw [mul_smul_comm, smul_mul_assoc, ← smul_add, hac 0 3 (by decide), smul_zero]
  · exact hac 1 0 (by decide)
  · exact absurd rfl hij
  · exact hac 1 2 (by decide)
  · show E 1 * (s • E 3) + s • E 3 * E 1 = 0
    rw [mul_smul_comm, smul_mul_assoc, ← smul_add, hac 1 3 (by decide), smul_zero]
  · exact hac 2 0 (by decide)
  · exact hac 2 1 (by decide)
  · exact absurd rfl hij
  · show E 2 * (s • E 3) + s • E 3 * E 2 = 0
    rw [mul_smul_comm, smul_mul_assoc, ← smul_add, hac 2 3 (by decide), smul_zero]
  · show s • E 3 * E 0 + E 0 * (s • E 3) = 0
    rw [mul_smul_comm, smul_mul_assoc, ← smul_add, hac 3 0 (by decide), smul_zero]
  · show s • E 3 * E 1 + E 1 * (s • E 3) = 0
    rw [mul_smul_comm, smul_mul_assoc, ← smul_add, hac 3 1 (by decide), smul_zero]
  · show s • E 3 * E 2 + E 2 * (s • E 3) = 0
    rw [mul_smul_comm, smul_mul_assoc, ← smul_add, hac 3 2 (by decide), smul_zero]
  · exact absurd rfl hij

/-- `canE` with the last member multiplied by `1 + I`: pairwise anticommuting, the last square is
`-2 I`, not real. -/
def sqE : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ := ![canE 0, canE 1, canE 2, (1 + I) • canE 3]

theorem extC_K_sq : canE 0 * canE 1 * (canE 0 * canE 1) = -1 := by
  tc_simp extC_canE_family

/-- The imaginary part of the trace against `canE 0 * canE 1` vanishes on the real span of the ten
products of `sqE`. -/
theorem extC_sqE_functional : ∀ M ∈ ten sqE, ((canE 0 * canE 1) * M).trace.im = 0 := by
  have h3 : (3 : Fin 4) ∉ ({0, 1} : Finset (Fin 4)) := by decide
  intro M hM
  unfold ten at hM
  induction hM using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨S, -, rfl⟩ := hx
    have e : cprod sqE S = (if (3 : Fin 4) ∈ S then 1 + I else 1) • cprod canE S :=
      extC_cprod_scale3 canE (1 + I) S
    rw [e, mul_smul_comm, Matrix.trace_smul]
    by_cases hS : S = {0, 1}
    · rw [hS, ite_eq_right h3, one_smul, cp_01, extC_K_sq]
      simp
    · have h0 := trace_mul_cprod extC_canE_family {0, 1} S (Ne.symm hS)
      rw [cp_01] at h0
      rw [h0]
      simp
  | zero => simp
  | add x y _ _ ihx ihy => rw [mul_add, Matrix.trace_add, Complex.add_im, ihx, ihy, add_zero]
  | smul r x _ ih => rw [mul_smul_comm, Matrix.trace_smul, Complex.smul_im, ih, smul_zero]

/-- The squares cannot be deleted from 19: if one square is a non-real scalar, the bracket of two
of the ten products is `4 I` times a third, outside their real span. -/
theorem ten_bracket_needs_squares :
    ∃ (E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (X Y : Matrix (Fin 4) (Fin 4) ℂ),
      (∀ i j, i ≠ j → E i * E j + E j * E i = 0) ∧ X ∈ ten E ∧ Y ∈ ten E ∧
        X * Y - Y * X ∉ ten E := by
  have hc : IsCliffordFamily canE := extC_canE_family
  refine ⟨sqE, cprod sqE {0, 3}, cprod sqE {1, 3}, extC_scale3_anti hc.2 (1 + I),
    ten_gen_mem sqE (by decide), ten_gen_mem sqE (by decide), fun hmem => ?_⟩
  have h := extC_sqE_functional _ hmem
  have m03 : (3 : Fin 4) ∈ ({0, 3} : Finset (Fin 4)) := by decide
  have m13 : (3 : Fin 4) ∈ ({1, 3} : Finset (Fin 4)) := by decide
  have eX : cprod sqE {0, 3} = (1 + I) • (canE 0 * canE 3) := by
    have e := extC_cprod_scale3 canE (1 + I) {0, 3}
    rw [ite_eq_left m03, cp_03 canE] at e
    exact e
  have eY : cprod sqE {1, 3} = (1 + I) • (canE 1 * canE 3) := by
    have e := extC_cprod_scale3 canE (1 + I) {1, 3}
    rw [ite_eq_left m13, cp_13 canE] at e
    exact e
  have e1 : canE 0 * canE 3 * (canE 1 * canE 3) = canE 0 * canE 1 := by tc_simp hc
  have e2 : canE 1 * canE 3 * (canE 0 * canE 3) = -(canE 0 * canE 1) := by tc_simp hc
  have hb : (1 + I) • (canE 0 * canE 3) * ((1 + I) • (canE 1 * canE 3)) -
      (1 + I) • (canE 1 * canE 3) * ((1 + I) • (canE 0 * canE 3)) =
        ((1 + I) * (1 + I)) • (canE 0 * canE 1) + ((1 + I) * (1 + I)) • (canE 0 * canE 1) := by
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, e1, e2, smul_neg, sub_neg_eq_add]
  rw [eX, eY, hb, mul_add, mul_smul_comm, extC_K_sq, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_neg, tr_one] at h
  norm_num at h

/-! ## 9. Statement 14: `h'`; statement 17: `hB`; statement 20: the Clifford hypotheses -/

/-- `h'` cannot be deleted from 14: no invertible matrix intertwines a Clifford family with the
zero family. -/
theorem pauli_needs_h' :
    ∃ E E' : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ, IsCliffordFamily E ∧
      ¬ ∃ S : Matrix (Fin 4) (Fin 4) ℂ, S.det ≠ 0 ∧ ∀ i, E' i * S = S * E i := by
  refine ⟨canE, zeroE, extC_canE_family, ?_⟩
  rintro ⟨S, hdet, hS⟩
  have h0 : (0 : Matrix (Fin 4) (Fin 4) ℂ) * S = S * canE0 := hS 0
  rw [zero_mul] at h0
  have hS0 : S = 0 := by
    calc S = S * canE0 * canE0 := by rw [mul_assoc, canE0_sq, mul_one]
      _ = 0 := by rw [← h0, zero_mul]
  apply hdet
  rw [hS0]
  simp

/-- `hB` cannot be deleted from 17: the bracket with `canE 0`, which is not in the span of the
six products, does not preserve the span of the four members. -/
theorem lorentz_action_needs_hB :
    ∃ (E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (B : Matrix (Fin 4) (Fin 4) ℂ),
      IsCliffordFamily E ∧
        ¬ ∃! A : Matrix (Fin 4) (Fin 4) ℝ, Aᵀ * etaR + etaR * A = 0 ∧
          ∀ k, B * E k - E k * B = ∑ l, (A l k : ℂ) • E l := by
  have hc : IsCliffordFamily canE := extC_canE_family
  refine ⟨canE, canE 0, hc, ?_⟩
  rintro ⟨A, ⟨-, hA⟩, -⟩
  have t0 : (canE 0 * canE 1 * canE 0).trace = 0 := by
    have h0 := trace_mul_cprod hc {0, 1} {0} (by decide)
    rwa [cp_01, cp_0] at h0
  have t1 : (canE 0 * canE 1 * canE 1).trace = 0 := by
    have h0 := trace_mul_cprod hc {0, 1} {1} (by decide)
    rwa [cp_01, cp_1] at h0
  have t2 : (canE 0 * canE 1 * canE 2).trace = 0 := by
    have h0 := trace_mul_cprod hc {0, 1} {2} (by decide)
    rwa [cp_01, cp_2] at h0
  have t3 : (canE 0 * canE 1 * canE 3).trace = 0 := by
    have h0 := trace_mul_cprod hc {0, 1} {3} (by decide)
    rwa [cp_01, cp_3] at h0
  have h2 : (canE 0 * canE 1 * (canE 0 * canE 1 - canE 1 * canE 0)).trace =
      (canE 0 * canE 1 * ∑ l, ((A l 1 : ℝ) : ℂ) • canE l).trace := by
    rw [hA 1]
  simp only [Fin.sum_univ_four, mul_add, mul_smul_comm, Matrix.trace_add, Matrix.trace_smul,
    t0, t1, t2, t3, smul_zero, add_zero] at h2
  rw [extC_canE_10, sub_neg_eq_add, mul_add, extC_K_sq, Matrix.trace_add, Matrix.trace_neg,
    tr_one] at h2
  norm_num at h2

/-- `h` cannot be deleted from 20. -/
theorem clifford_conj_unitary_needs_h :
    ∃ (G : Matrix (Fin 4) (Fin 4) ℂ) (E E' : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ),
      Gᴴ = G ∧ G ≠ 0 ∧ IsCliffordFor G E' ∧
        ¬ ∃ U : Matrix (Fin 4) (Fin 4) ℂ, IsUnitaryFor G U ∧
          ((∀ i, E' i * U = U * E i) ∨ (∀ i, E' i * U = -(U * E i))) := by
  refine ⟨twisted 1 (-1) 1, zeroE, canE, twisted_hermitian 1 (-1) 1, tw_ne, canE_clifford, ?_⟩
  rintro ⟨U, hU, hcase⟩
  have h0 : canE0 * U = 0 := by
    rcases hcase with hc | hc
    · have h' : canE0 * U = U * 0 := hc 0
      rwa [mul_zero] at h'
    · have h' : canE0 * U = -(U * 0) := hc 0
      rwa [mul_zero, neg_zero] at h'
  have hU0 : U = 0 := by
    calc U = canE0 * (canE0 * U) := by rw [← mul_assoc, canE0_sq, one_mul]
      _ = 0 := by rw [h0, mul_zero]
  have hG : Uᴴ * twisted 1 (-1) 1 * U = twisted 1 (-1) 1 := hU
  rw [hU0, mul_zero] at hG
  exact tw_ne hG.symm

/-- `h'` cannot be deleted from 20. -/
theorem clifford_conj_unitary_needs_h' :
    ∃ (G : Matrix (Fin 4) (Fin 4) ℂ) (E E' : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ),
      Gᴴ = G ∧ G ≠ 0 ∧ IsCliffordFor G E ∧
        ¬ ∃ U : Matrix (Fin 4) (Fin 4) ℂ, IsUnitaryFor G U ∧
          ((∀ i, E' i * U = U * E i) ∨ (∀ i, E' i * U = -(U * E i))) := by
  refine ⟨twisted 1 (-1) 1, canE, zeroE, twisted_hermitian 1 (-1) 1, tw_ne, canE_clifford, ?_⟩
  rintro ⟨U, hU, hcase⟩
  have h0 : U * canE0 = 0 := by
    rcases hcase with hc | hc
    · have h' : (0 : Matrix (Fin 4) (Fin 4) ℂ) * U = U * canE0 := hc 0
      rw [zero_mul] at h'
      exact h'.symm
    · have h' : (0 : Matrix (Fin 4) (Fin 4) ℂ) * U = -(U * canE0) := hc 0
      rw [zero_mul] at h'
      exact neg_eq_zero.mp h'.symm
  have hU0 : U = 0 := by
    calc U = U * canE0 * canE0 := by rw [mul_assoc, canE0_sq, mul_one]
      _ = 0 := by rw [h0, zero_mul]
  have hG : Uᴴ * twisted 1 (-1) 1 * U = twisted 1 (-1) 1 := hU
  rw [hU0, mul_zero] at hG
  exact tw_ne hG.symm

end

end TwistedClifford
