module

public import TwistedClifford.Torus

@[expose] public section

/-!
# Uniqueness of the Hermitian form carrying a Clifford set

* `commutant_scalar_aux` — a matrix commuting with four pairwise anticommuting matrices of squares
  `+1, +1, +1, -1` on `ℂ⁴` is a scalar.
* `form_unique_of_det_ne_zero` — if `E` is a Clifford set for a nondegenerate Hermitian `G`, any
  Hermitian `G'` for which every `E i` is self-adjoint is a real multiple of `G`.

Route for `commutant_scalar_aux`: with `A = E 0`, `K = E 2 * E 3`, `B = E 1`, `L = I • (E 1 * E 2)`,
`A` and `K` are commuting involutions, `B` flips the sign of `A` and fixes `K`, `L` fixes `A` and
flips `K`.  An eigenvector of `X` is refined to a joint eigenvector `w` of `(A, K)`; then
`w, B w, L w, B L w` are eigenvectors of `A + 2 K` with four distinct eigenvalues, hence a basis,
and `X` acts on each by the same scalar.
-/

open Matrix Complex

namespace TwistedClifford

noncomputable section

/-! ### Small algebra helpers -/

theorem assoc_anti {R : Type*} [Ring R] {x y : R} (h : x * y = -(y * x)) (z : R) :
    x * (y * z) = -(y * (x * z)) := by
  rw [← mul_assoc, h, neg_mul, mul_assoc]

theorem comm_mul {R : Type*} [Ring R] {X P Q : R} (hP : X * P = P * X) (hQ : X * Q = Q * X) :
    X * (P * Q) = P * Q * X := by
  rw [← mul_assoc, hP, mul_assoc, hQ, mul_assoc]

/-! ### Eigenvector bookkeeping -/

theorem comm_eig {M N : Matrix (Fin 4) (Fin 4) ℂ} (h : M * N = N * M) {w : Fin 4 → ℂ} {t : ℂ}
    (hw : M *ᵥ w = t • w) : M *ᵥ (N *ᵥ w) = t • (N *ᵥ w) := by
  rw [Matrix.mulVec_mulVec, h, ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_smul]

theorem anti_eig {M N : Matrix (Fin 4) (Fin 4) ℂ} (h : M * N = -(N * M)) {w : Fin 4 → ℂ} {t : ℂ}
    (hw : M *ᵥ w = t • w) : M *ᵥ (N *ᵥ w) = (-t) • (N *ᵥ w) := by
  rw [Matrix.mulVec_mulVec, h, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_smul,
    neg_smul]

theorem mulVec_ne_zero_of_sq {S : Matrix (Fin 4) (Fin 4) ℂ} (hSS : S * S = 1) {w : Fin 4 → ℂ}
    (hw : w ≠ 0) : S *ᵥ w ≠ 0 := by
  intro h
  apply hw
  calc w = (S * S) *ᵥ w := by rw [hSS, Matrix.one_mulVec]
    _ = S *ᵥ (S *ᵥ w) := by rw [Matrix.mulVec_mulVec]
    _ = 0 := by rw [h, Matrix.mulVec_zero]

/-- An involution `S` has an eigenvector of eigenvalue `±1` inside any nonzero `S`-stable family:
from `v ≠ 0` we get `w ≠ 0` with `S w = ± w`, and `w` inherits every eigen-relation of `v` for
operators commuting with `S`. -/
theorem refine_eig {S : Matrix (Fin 4) (Fin 4) ℂ} (hSS : S * S = 1) {v : Fin 4 → ℂ}
    (hv : v ≠ 0) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ ∃ w : Fin 4 → ℂ, w ≠ 0 ∧ S *ᵥ w = s • w ∧
      ∀ T : Matrix (Fin 4) (Fin 4) ℂ, T * S = S * T → ∀ t : ℂ, T *ᵥ v = t • v →
        T *ᵥ w = t • w := by
  by_cases h : v + S *ᵥ v = 0
  · refine ⟨-1, Or.inr rfl, v, hv, ?_, fun T _ t ht => ht⟩
    rw [neg_one_smul]
    exact eq_neg_of_add_eq_zero_right h
  · refine ⟨1, Or.inl rfl, v + S *ᵥ v, h, ?_, ?_⟩
    · rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hSS, Matrix.one_mulVec, one_smul, add_comm]
    · intro T hTS t ht
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hTS, ← Matrix.mulVec_mulVec, ht,
        Matrix.mulVec_smul, smul_add]

/-- The four joint eigenvalues of `A + 2 K` are distinct. -/
theorem ev_inj {a b : ℂ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    Function.Injective ![a + 2 * b, -a + 2 * b, a + 2 * -b, -a + 2 * -b] := by
  intro i j hij
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    fin_cases i <;> fin_cases j <;>
    first
      | rfl
      | (exfalso; norm_num at hij)

/-- A matrix acting by the scalar `μ` on four linearly independent vectors of `ℂ⁴` is `μ • 1`. -/
theorem eq_smul_one_of_basis {X : Matrix (Fin 4) (Fin 4) ℂ} {μ : ℂ} {u : Fin 4 → Fin 4 → ℂ}
    (hli : LinearIndependent ℂ u) (hXu : ∀ j, X *ᵥ u j = μ • u j) : X = μ • 1 := by
  have hunit : IsUnit (Matrix.of u)ᵀ := Matrix.linearIndependent_cols_iff_isUnit.mp hli
  have hXU : X * (Matrix.of u)ᵀ = μ • (Matrix.of u)ᵀ := by
    ext i j
    exact congrFun (hXu j) i
  obtain ⟨V, hV⟩ := hunit.exists_right_inv
  calc X = X * ((Matrix.of u)ᵀ * V) := by rw [hV, mul_one]
    _ = X * (Matrix.of u)ᵀ * V := by rw [mul_assoc]
    _ = μ • (Matrix.of u)ᵀ * V := by rw [hXU]
    _ = μ • ((Matrix.of u)ᵀ * V) := by rw [smul_mul_assoc]
    _ = μ • 1 := by rw [hV]

/-! ### The abstract statement: two commuting involutions and two sign-flippers -/

theorem scalar_of_four {A K B L X : Matrix (Fin 4) (Fin 4) ℂ}
    (hAA : A * A = 1) (hKK : K * K = 1) (hAK : A * K = K * A)
    (hBB : B * B = 1) (hLL : L * L = 1)
    (hAB : A * B = -(B * A)) (hKB : K * B = B * K)
    (hAL : A * L = L * A) (hKL : K * L = -(L * K))
    (hXA : X * A = A * X) (hXK : X * K = K * X) (hXB : X * B = B * X) (hXL : X * L = L * X) :
    ∃ c : ℂ, X = c • 1 := by
  -- an eigenvector of `X`
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Matrix.toLin' X)
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hv0 : v ≠ 0 := hv.2
  have hXv : X *ᵥ v = μ • v := by
    have h1 := hv.apply_eq_smul
    rwa [Matrix.toLin'_apply] at h1
  -- refine to a joint eigenvector of `A` and `K`
  obtain ⟨a, ha, w₁, hw₁0, hAw₁, hpres₁⟩ := refine_eig hAA hv0
  have hXw₁ : X *ᵥ w₁ = μ • w₁ := hpres₁ X hXA μ hXv
  obtain ⟨b, hb, w, hw0, hKw, hpres⟩ := refine_eig hKK hw₁0
  have hXw : X *ᵥ w = μ • w := hpres X hXK μ hXw₁
  have hAw : A *ᵥ w = a • w := hpres A hAK a hAw₁
  -- the four vectors `w, B w, L w, B L w`
  have hA1 : A *ᵥ (B *ᵥ w) = (-a) • (B *ᵥ w) := anti_eig hAB hAw
  have hK1 : K *ᵥ (B *ᵥ w) = b • (B *ᵥ w) := comm_eig hKB hKw
  have hA2 : A *ᵥ (L *ᵥ w) = a • (L *ᵥ w) := comm_eig hAL hAw
  have hK2 : K *ᵥ (L *ᵥ w) = (-b) • (L *ᵥ w) := anti_eig hKL hKw
  have hA3 : A *ᵥ (B *ᵥ (L *ᵥ w)) = (-a) • (B *ᵥ (L *ᵥ w)) := anti_eig hAB hA2
  have hK3 : K *ᵥ (B *ᵥ (L *ᵥ w)) = (-b) • (B *ᵥ (L *ᵥ w)) := comm_eig hKB hK2
  have n1 : B *ᵥ w ≠ 0 := mulVec_ne_zero_of_sq hBB hw0
  have n2 : L *ᵥ w ≠ 0 := mulVec_ne_zero_of_sq hLL hw0
  have n3 : B *ᵥ (L *ᵥ w) ≠ 0 := mulVec_ne_zero_of_sq hBB n2
  have hX1 : X *ᵥ (B *ᵥ w) = μ • (B *ᵥ w) := comm_eig hXB hXw
  have hX2 : X *ᵥ (L *ᵥ w) = μ • (L *ᵥ w) := comm_eig hXL hXw
  have hX3 : X *ᵥ (B *ᵥ (L *ᵥ w)) = μ • (B *ᵥ (L *ᵥ w)) := comm_eig hXB hX2
  -- they are eigenvectors of `A + 2 K` with four distinct eigenvalues
  have hT : ∀ (u : Fin 4 → ℂ) (s t : ℂ), A *ᵥ u = s • u → K *ᵥ u = t • u →
      Matrix.toLin' (A + (2 : ℂ) • K) u = (s + 2 * t) • u := by
    intro u s t h1 h2
    rw [Matrix.toLin'_apply, Matrix.add_mulVec, Matrix.smul_mulVec, h1, h2, smul_smul,
      ← add_smul]
  have hli : LinearIndependent ℂ ![w, B *ᵥ w, L *ᵥ w, B *ᵥ (L *ᵥ w)] := by
    refine Module.End.eigenvectors_linearIndependent' (Matrix.toLin' (A + (2 : ℂ) • K))
      ![a + 2 * b, -a + 2 * b, a + 2 * -b, -a + 2 * -b] (ev_inj ha hb) _ ?_
    intro i
    fin_cases i
    · exact Module.End.hasEigenvector_iff.mpr
        ⟨Module.End.mem_eigenspace_iff.mpr (hT _ _ _ hAw hKw), hw0⟩
    · exact Module.End.hasEigenvector_iff.mpr
        ⟨Module.End.mem_eigenspace_iff.mpr (hT _ _ _ hA1 hK1), n1⟩
    · exact Module.End.hasEigenvector_iff.mpr
        ⟨Module.End.mem_eigenspace_iff.mpr (hT _ _ _ hA2 hK2), n2⟩
    · exact Module.End.hasEigenvector_iff.mpr
        ⟨Module.End.mem_eigenspace_iff.mpr (hT _ _ _ hA3 hK3), n3⟩
  refine ⟨μ, eq_smul_one_of_basis hli ?_⟩
  intro j
  fin_cases j
  · exact hXw
  · exact hX1
  · exact hX2
  · exact hX3

/-! ### The commutant of a Clifford set is scalar -/

/-- A matrix commuting with four pairwise anticommuting `4 × 4` complex matrices whose squares are
`+1, +1, +1, -1` is a scalar matrix. -/
theorem commutant_scalar_aux {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    (hsq : ∀ i, E i * E i = eta i • (1 : Matrix (Fin 4) (Fin 4) ℂ))
    (hac : ∀ i j, i ≠ j → E i * E j + E j * E i = 0)
    {X : Matrix (Fin 4) (Fin 4) ℂ} (hX : ∀ i, X * E i = E i * X) : ∃ c : ℂ, X = c • 1 := by
  have e0 : eta 0 = 1 := ite_eq_right (by decide)
  have e1 : eta 1 = 1 := ite_eq_right (by decide)
  have e2 : eta 2 = 1 := ite_eq_right (by decide)
  have e3 : eta 3 = -1 := ite_eq_left rfl
  have s0 : E 0 * E 0 = 1 := by rw [hsq 0, e0, one_smul]
  have s1 : E 1 * E 1 = 1 := by rw [hsq 1, e1, one_smul]
  have s2 : E 2 * E 2 = 1 := by rw [hsq 2, e2, one_smul]
  have s3 : E 3 * E 3 = -1 := by rw [hsq 3, e3, neg_smul, one_smul]
  have s2' : ∀ z, E 2 * (E 2 * z) = z := fun z => by rw [← mul_assoc, s2, one_mul]
  have r10 : E 1 * E 0 = -(E 0 * E 1) := eq_neg_of_add_eq_zero_left (hac 1 0 (by decide))
  have r20 : E 2 * E 0 = -(E 0 * E 2) := eq_neg_of_add_eq_zero_left (hac 2 0 (by decide))
  have r30 : E 3 * E 0 = -(E 0 * E 3) := eq_neg_of_add_eq_zero_left (hac 3 0 (by decide))
  have r21 : E 2 * E 1 = -(E 1 * E 2) := eq_neg_of_add_eq_zero_left (hac 2 1 (by decide))
  have r31 : E 3 * E 1 = -(E 1 * E 3) := eq_neg_of_add_eq_zero_left (hac 3 1 (by decide))
  have r32 : E 3 * E 2 = -(E 2 * E 3) := eq_neg_of_add_eq_zero_left (hac 3 2 (by decide))
  have r10' := assoc_anti r10
  have r20' := assoc_anti r20
  have r21' := assoc_anti r21
  have r31' := assoc_anti r31
  have r32' := assoc_anti r32
  have rels :
      (E 2 * E 3) * (E 2 * E 3) = 1 ∧
      E 0 * (E 2 * E 3) = (E 2 * E 3) * E 0 ∧
      (I • (E 1 * E 2)) * (I • (E 1 * E 2)) = 1 ∧
      E 0 * E 1 = -(E 1 * E 0) ∧
      (E 2 * E 3) * E 1 = E 1 * (E 2 * E 3) ∧
      E 0 * (I • (E 1 * E 2)) = (I • (E 1 * E 2)) * E 0 ∧
      (E 2 * E 3) * (I • (E 1 * E 2)) = -((I • (E 1 * E 2)) * (E 2 * E 3)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [mul_assoc, r10, r20, r30, r31, r32, r10', r20', r21', r31', r32',
        s1, s2, s3, s2', mul_neg, neg_neg, mul_one,
        smul_mul_assoc, mul_smul_comm, smul_smul, smul_neg, neg_smul, one_smul, Complex.I_mul_I]
  obtain ⟨hKK, hAK, hLL, hAB, hKB, hAL, hKL⟩ := rels
  have hXK : X * (E 2 * E 3) = (E 2 * E 3) * X := comm_mul (hX 2) (hX 3)
  have hXL : X * (I • (E 1 * E 2)) = (I • (E 1 * E 2)) * X := by
    rw [mul_smul_comm, smul_mul_assoc, comm_mul (hX 1) (hX 2)]
  exact scalar_of_four s0 hKK hAK s1 hLL hAB hKB hAL hKL (hX 0) hXK (hX 1) hXL

/-! ### Uniqueness of the form -/

/-- If `E` is a Clifford set for the nondegenerate Hermitian form `G`, then any Hermitian `G'`
for which every `E i` is self-adjoint is a real multiple of `G`. -/
theorem form_unique_of_det_ne_zero {G G' : Matrix (Fin 4) (Fin 4) ℂ}
    {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    (hG : Gᴴ = G) (hG' : G'ᴴ = G') (hdet : G.det ≠ 0) (h : IsCliffordFor G E)
    (h' : ∀ i, IsSelfAdjointFor G' (E i)) : ∃ c : ℝ, G' = (c : ℂ) • G := by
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
  have hG'c : G' = c • G := by
    calc G' = G * G⁻¹ * G' := by rw [hGi, one_mul]
      _ = G * (G⁻¹ * G') := by rw [mul_assoc]
      _ = G * (c • 1) := by rw [hc]
      _ = c • G := by rw [mul_smul_comm, mul_one]
  -- reality of `c`
  have hcc : c • G = star c • G := by
    calc c • G = G' := hG'c.symm
      _ = G'ᴴ := hG'.symm
      _ = (c • G)ᴴ := by rw [← hG'c]
      _ = star c • Gᴴ := Matrix.conjTranspose_smul c G
      _ = star c • G := by rw [hG]
  obtain ⟨i, j, hij⟩ : ∃ i j, G i j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hdet
    have hG0 : G = 0 := by
      ext i j
      exact hcon i j
    rw [hG0]
    exact Matrix.det_zero
  have hentry : c * G i j = star c * G i j := congrFun (congrFun hcc i) j
  have hstar : (starRingEnd ℂ) c = c := (mul_right_cancel₀ hij hentry).symm
  refine ⟨c.re, ?_⟩
  rw [Complex.conj_eq_iff_re.mp hstar]
  exact hG'c

end

end TwistedClifford
