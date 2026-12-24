module

public import TwistedClifford.Main
public import TwistedClifford.Unique

@[expose] public section

/-!
# Hypothesis controls and sharpened forms

Every theorem here is kernel-checked: either a counterexample showing that a hypothesis of a
theorem of `Main.lean`, `Unique.lean` or `Torus.lean` cannot be deleted, or a strengthening showing
that a hypothesis is superfluous / can be weakened, or a non-vacuity / definition-alignment check.
`Solution.lean` proves the compared statements from the sharpened forms; the `*_needs_*`
counterexamples are not compared.

Key general fact proved here:
`clifford_eq_zero_of_det_eq_zero_aux` — a form `G` (no Hermitian hypothesis) that admits a Clifford
set is either `0` or nondegenerate.  Consequences:
* `form_unique_of_ne_zero` — `hdet` in `form_unique_of_det_ne_zero` can be weakened to `G ≠ 0`;
* `exists_clifford_iff_of_g` — `h₀ h₁` in `exists_clifford_iff_of_ne_zero` are superfluous;
* `torus_clifford_iff_of_ne_zero` — `hdet` in `torus_clifford_iff_of_det_ne_zero` can be weakened
  to `G ≠ 0`;
* `exists_clifford_iff_needs_hg` — `hg` cannot be deleted.
-/

open Matrix Complex

namespace TwistedClifford

noncomputable section

/-! ## A. A form with a Clifford set is zero or nondegenerate -/

/-- `refine_eig` of `Unique.lean`, staying inside the kernel of `N`. -/
theorem refine_eig_ker {S N : Matrix (Fin 4) (Fin 4) ℂ} (hSS : S * S = 1)
    (hS : ∀ u : Fin 4 → ℂ, N *ᵥ u = 0 → N *ᵥ (S *ᵥ u) = 0) {v : Fin 4 → ℂ}
    (hv : v ≠ 0) (hNv : N *ᵥ v = 0) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ ∃ w : Fin 4 → ℂ, w ≠ 0 ∧ N *ᵥ w = 0 ∧ S *ᵥ w = s • w ∧
      ∀ T : Matrix (Fin 4) (Fin 4) ℂ, T * S = S * T → ∀ t : ℂ, T *ᵥ v = t • v →
        T *ᵥ w = t • w := by
  by_cases h : v + S *ᵥ v = 0
  · refine ⟨-1, Or.inr rfl, v, hv, hNv, ?_, fun T _ t ht => ht⟩
    rw [neg_one_smul]
    exact eq_neg_of_add_eq_zero_right h
  · refine ⟨1, Or.inl rfl, v + S *ᵥ v, h, ?_, ?_, ?_⟩
    · rw [Matrix.mulVec_add, hNv, hS v hNv, add_zero]
    · rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hSS, Matrix.one_mulVec, one_smul, add_comm]
    · intro T hTS t ht
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hTS, ← Matrix.mulVec_mulVec, ht,
        Matrix.mulVec_smul, smul_add]

/-- If the kernel of `N` is stable under two commuting involutions and two sign-flippers and is
nonzero, then `N = 0` (the kernel contains a basis). -/
theorem ker_stable_eq_zero {A K B L N : Matrix (Fin 4) (Fin 4) ℂ}
    (hAA : A * A = 1) (hKK : K * K = 1) (hAK : A * K = K * A)
    (hBB : B * B = 1) (hLL : L * L = 1)
    (hAB : A * B = -(B * A)) (hKB : K * B = B * K)
    (hAL : A * L = L * A) (hKL : K * L = -(L * K))
    (sA : ∀ u : Fin 4 → ℂ, N *ᵥ u = 0 → N *ᵥ (A *ᵥ u) = 0)
    (sK : ∀ u : Fin 4 → ℂ, N *ᵥ u = 0 → N *ᵥ (K *ᵥ u) = 0)
    (sB : ∀ u : Fin 4 → ℂ, N *ᵥ u = 0 → N *ᵥ (B *ᵥ u) = 0)
    (sL : ∀ u : Fin 4 → ℂ, N *ᵥ u = 0 → N *ᵥ (L *ᵥ u) = 0)
    {v : Fin 4 → ℂ} (hv0 : v ≠ 0) (hNv : N *ᵥ v = 0) : N = 0 := by
  obtain ⟨a, ha, w₁, hw₁0, hNw₁, hAw₁, -⟩ := refine_eig_ker hAA sA hv0 hNv
  obtain ⟨b, hb, w, hw0, hNw, hKw, hpres⟩ := refine_eig_ker hKK sK hw₁0 hNw₁
  have hAw : A *ᵥ w = a • w := hpres A hAK a hAw₁
  have hA1 : A *ᵥ (B *ᵥ w) = (-a) • (B *ᵥ w) := anti_eig hAB hAw
  have hK1 : K *ᵥ (B *ᵥ w) = b • (B *ᵥ w) := comm_eig hKB hKw
  have hA2 : A *ᵥ (L *ᵥ w) = a • (L *ᵥ w) := comm_eig hAL hAw
  have hK2 : K *ᵥ (L *ᵥ w) = (-b) • (L *ᵥ w) := anti_eig hKL hKw
  have hA3 : A *ᵥ (B *ᵥ (L *ᵥ w)) = (-a) • (B *ᵥ (L *ᵥ w)) := anti_eig hAB hA2
  have hK3 : K *ᵥ (B *ᵥ (L *ᵥ w)) = (-b) • (B *ᵥ (L *ᵥ w)) := comm_eig hKB hK2
  have n1 : B *ᵥ w ≠ 0 := mulVec_ne_zero_of_sq hBB hw0
  have n2 : L *ᵥ w ≠ 0 := mulVec_ne_zero_of_sq hLL hw0
  have n3 : B *ᵥ (L *ᵥ w) ≠ 0 := mulVec_ne_zero_of_sq hBB n2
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
  have z : ∀ u : Fin 4 → ℂ, N *ᵥ u = 0 → N *ᵥ u = (0 : ℂ) • u := by
    intro u hu
    rw [zero_smul]
    exact hu
  have h0 : N = (0 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    refine eq_smul_one_of_basis hli ?_
    intro j
    fin_cases j
    · exact z w hNw
    · exact z (B *ᵥ w) (sB w hNw)
    · exact z (L *ᵥ w) (sL w hNw)
    · exact z (B *ᵥ (L *ᵥ w)) (sB _ (sL w hNw))
  rw [h0, zero_smul]

/-- The relations used in `commutant_scalar_aux`, exported (copied from its proof). -/
theorem clifford_rels {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    (hsq : ∀ i, E i * E i = eta i • (1 : Matrix (Fin 4) (Fin 4) ℂ))
    (hac : ∀ i j, i ≠ j → E i * E j + E j * E i = 0) :
    E 0 * E 0 = 1 ∧ E 1 * E 1 = 1 ∧
      (E 2 * E 3) * (E 2 * E 3) = 1 ∧
      E 0 * (E 2 * E 3) = (E 2 * E 3) * E 0 ∧
      (I • (E 1 * E 2)) * (I • (E 1 * E 2)) = 1 ∧
      E 0 * E 1 = -(E 1 * E 0) ∧
      (E 2 * E 3) * E 1 = E 1 * (E 2 * E 3) ∧
      E 0 * (I • (E 1 * E 2)) = (I • (E 1 * E 2)) * E 0 ∧
      (E 2 * E 3) * (I • (E 1 * E 2)) = -((I • (E 1 * E 2)) * (E 2 * E 3)) := by
  have s0 : E 0 * E 0 = 1 := by rw [hsq 0, eta_zero, one_smul]
  have s1 : E 1 * E 1 = 1 := by rw [hsq 1, eta_one, one_smul]
  have s2 : E 2 * E 2 = 1 := by rw [hsq 2, eta_two, one_smul]
  have s3 : E 3 * E 3 = -1 := by rw [hsq 3, eta_three, neg_smul, one_smul]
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
  exact ⟨s0, s1, rels⟩

/-- The kernel of `G` is stable under any `G`-self-adjoint operator. -/
theorem selfAdjoint_ker_stable {G E : Matrix (Fin 4) (Fin 4) ℂ} (hE : IsSelfAdjointFor G E)
    (u : Fin 4 → ℂ) (hu : G *ᵥ u = 0) : G *ᵥ (E *ᵥ u) = 0 := by
  have h : Eᴴ * G = G * E := hE
  rw [Matrix.mulVec_mulVec, ← h, ← Matrix.mulVec_mulVec, hu, Matrix.mulVec_zero]

/-- **A form that admits a Clifford set is zero or nondegenerate** (no Hermitian hypothesis). -/
theorem clifford_eq_zero_of_det_eq_zero_aux {G : Matrix (Fin 4) (Fin 4) ℂ}
    {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFor G E) (hdet : G.det = 0) :
    G = 0 := by
  obtain ⟨hsa, hsq, hac⟩ := h
  obtain ⟨hAA, hBB, hKK, hAK, hLL, hAB, hKB, hAL, hKL⟩ := clifford_rels hsq hac
  obtain ⟨v, hv0, hGv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have st : ∀ i (u : Fin 4 → ℂ), G *ᵥ u = 0 → G *ᵥ (E i *ᵥ u) = 0 :=
    fun i u hu => selfAdjoint_ker_stable (hsa i) u hu
  refine ker_stable_eq_zero hAA hKK hAK hBB hLL hAB hKB hAL hKL (st 0) ?_ (st 1) ?_ hv0 hGv
  · intro u hu
    rw [← Matrix.mulVec_mulVec]
    exact st 2 _ (st 3 u hu)
  · intro u hu
    rw [Matrix.smul_mulVec, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, st 1 _ (st 2 u hu),
      smul_zero]

theorem clifford_det_ne_zero {G : Matrix (Fin 4) (Fin 4) ℂ}
    {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFor G E) (hG : G ≠ 0) : G.det ≠ 0 :=
  fun hdet => hG (clifford_eq_zero_of_det_eq_zero_aux h hdet)

/-! ## B. Small helpers -/

theorem twisted_ne_zero_of_g {g₀ g₁ : ℝ} {g : ℂ} (hg : g ≠ 0) : twisted g₀ g₁ g ≠ 0 := by
  intro h
  apply hg
  have := congrFun (congrFun h 2) 3
  simpa using this

theorem tw_ne : twisted 1 (-1) 1 ≠ 0 := twisted_ne_zero_of_g one_ne_zero

theorem selfAdjoint_smul_form (c : ℂ) {G E : Matrix (Fin 4) (Fin 4) ℂ}
    (h : IsSelfAdjointFor G E) : IsSelfAdjointFor (c • G) E := by
  have h' : Eᴴ * G = G * E := h
  show Eᴴ * (c • G) = (c • G) * E
  rw [mul_smul_comm, smul_mul_assoc, h']

/-- The zero form has a Clifford set (self-adjointness is vacuous for `G = 0`). -/
theorem canE_clifford_zero : IsCliffordFor 0 canE :=
  ⟨fun i => by
      show (canE i)ᴴ * 0 = 0 * canE i
      rw [mul_zero, zero_mul],
    canE_clifford.2.1, canE_clifford.2.2⟩

/-- `I • G` is not Hermitian but still carries the same Clifford set. -/
theorem canE_clifford_I : IsCliffordFor (I • twisted 1 (-1) 1) canE :=
  ⟨fun i => selfAdjoint_smul_form I (canE_clifford.1 i), canE_clifford.2.1, canE_clifford.2.2⟩

theorem I_tw_ne : I • twisted 1 (-1) 1 ≠ 0 := smul_ne_zero I_ne_zero tw_ne

theorem twisted_std_not_scalar :
    ¬ ∃ c : ℂ, twisted 1 (-1) 1 = c • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  rintro ⟨c, hc⟩
  have h0 : ((1 : ℝ) : ℂ) = c := by simpa using congrFun (congrFun hc 0) 0
  have h1 : ((-1 : ℝ) : ℂ) = c := by simpa using congrFun (congrFun hc 1) 1
  have := h0.trans h1.symm
  norm_num at this

theorem eta_ne_zero (i : Fin 4) : eta i ≠ 0 := by
  unfold eta
  split_ifs <;> norm_num

/-! ## C. `form_unique_of_det_ne_zero` -/

/-- Hypothesis set of `form_unique_of_det_ne_zero` is inhabited. -/
theorem form_unique_hyps_inhabited :
    ∃ (G G' : Matrix (Fin 4) (Fin 4) ℂ) (E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ),
      Gᴴ = G ∧ G'ᴴ = G' ∧ G.det ≠ 0 ∧ IsCliffordFor G E ∧ ∀ i, IsSelfAdjointFor G' (E i) :=
  ⟨twisted 1 (-1) 1, twisted 1 (-1) 1, canE, twisted_hermitian _ _ _, twisted_hermitian _ _ _,
    clifford_det_ne_zero canE_clifford tw_ne, canE_clifford, canE_clifford.1⟩

/-- `hdet` cannot be deleted from `form_unique_of_det_ne_zero`: `G = 0`. -/
theorem form_unique_needs_det :
    ∃ (G G' : Matrix (Fin 4) (Fin 4) ℂ) (E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ),
      Gᴴ = G ∧ G'ᴴ = G' ∧ IsCliffordFor G E ∧ (∀ i, IsSelfAdjointFor G' (E i)) ∧
        ¬ ∃ c : ℝ, G' = (c : ℂ) • G := by
  refine ⟨0, twisted 1 (-1) 1, canE, conjTranspose_zero, twisted_hermitian _ _ _,
    canE_clifford_zero, canE_clifford.1, ?_⟩
  rintro ⟨c, hc⟩
  rw [smul_zero] at hc
  exact tw_ne hc

/-- ... but `hdet` can be weakened to `G ≠ 0`. -/
theorem form_unique_of_ne_zero {G G' : Matrix (Fin 4) (Fin 4) ℂ}
    {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    (hG : Gᴴ = G) (hG' : G'ᴴ = G') (hne : G ≠ 0) (h : IsCliffordFor G E)
    (h' : ∀ i, IsSelfAdjointFor G' (E i)) : ∃ c : ℝ, G' = (c : ℂ) • G :=
  form_unique_of_det_ne_zero hG hG' (clifford_det_ne_zero h hne) h h'

/-- `hG'` cannot be deleted from `form_unique_of_det_ne_zero`: `G' = I • G`. -/
theorem form_unique_needs_hG' :
    ∃ (G G' : Matrix (Fin 4) (Fin 4) ℂ) (E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ),
      Gᴴ = G ∧ G.det ≠ 0 ∧ IsCliffordFor G E ∧ (∀ i, IsSelfAdjointFor G' (E i)) ∧
        ¬ ∃ c : ℝ, G' = (c : ℂ) • G := by
  refine ⟨twisted 1 (-1) 1, I • twisted 1 (-1) 1, canE, twisted_hermitian _ _ _,
    clifford_det_ne_zero canE_clifford tw_ne, canE_clifford, canE_clifford_I.1, ?_⟩
  rintro ⟨c, hc⟩
  have h00 := congrArg Complex.im (congrFun (congrFun hc 0) 0)
  simp at h00

/-- `hG` cannot be deleted from `form_unique_of_det_ne_zero`: `G = I • G'`. -/
theorem form_unique_needs_hG :
    ∃ (G G' : Matrix (Fin 4) (Fin 4) ℂ) (E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ),
      G'ᴴ = G' ∧ G.det ≠ 0 ∧ IsCliffordFor G E ∧ (∀ i, IsSelfAdjointFor G' (E i)) ∧
        ¬ ∃ c : ℝ, G' = (c : ℂ) • G := by
  refine ⟨I • twisted 1 (-1) 1, twisted 1 (-1) 1, canE, twisted_hermitian _ _ _,
    clifford_det_ne_zero canE_clifford_I I_tw_ne, canE_clifford_I, canE_clifford.1, ?_⟩
  rintro ⟨c, hc⟩
  have h00 := congrArg Complex.re (congrFun (congrFun hc 0) 0)
  simp at h00

/-- `h'` cannot be deleted from `form_unique_of_det_ne_zero`. -/
theorem form_unique_needs_h' :
    ∃ (G G' : Matrix (Fin 4) (Fin 4) ℂ) (E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ),
      Gᴴ = G ∧ G'ᴴ = G' ∧ G.det ≠ 0 ∧ IsCliffordFor G E ∧ ¬ ∃ c : ℝ, G' = (c : ℂ) • G := by
  refine ⟨twisted 1 (-1) 1, twisted 1 1 1, canE, twisted_hermitian _ _ _, twisted_hermitian _ _ _,
    clifford_det_ne_zero canE_clifford tw_ne, canE_clifford, ?_⟩
  rintro ⟨c, hc⟩
  have h0 := congrArg Complex.re (congrFun (congrFun hc 0) 0)
  have h1 := congrArg Complex.re (congrFun (congrFun hc 1) 1)
  simp at h0 h1
  linarith

/-- The Clifford relations (squares, anticommutation) cannot be deleted from
`form_unique_of_det_ne_zero`, even keeping `G`-self-adjointness: `E i = 1`. -/
theorem form_unique_needs_clifford_relations :
    ∃ (G G' : Matrix (Fin 4) (Fin 4) ℂ) (E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ),
      Gᴴ = G ∧ G'ᴴ = G' ∧ G.det ≠ 0 ∧ (∀ i, IsSelfAdjointFor G (E i)) ∧
        (∀ i, IsSelfAdjointFor G' (E i)) ∧ ¬ ∃ c : ℝ, G' = (c : ℂ) • G := by
  have sa : ∀ H : Matrix (Fin 4) (Fin 4) ℂ, IsSelfAdjointFor H 1 := by
    intro H
    show (1 : Matrix (Fin 4) (Fin 4) ℂ)ᴴ * H = H * 1
    rw [conjTranspose_one, one_mul, mul_one]
  refine ⟨1, twisted 1 (-1) 1, fun _ => 1, conjTranspose_one, twisted_hermitian _ _ _, ?_,
    fun _ => sa _, fun _ => sa _, ?_⟩
  · rw [Matrix.det_one]
    exact one_ne_zero
  · rintro ⟨c, hc⟩
    exact twisted_std_not_scalar ⟨(c : ℂ), hc⟩

/-! ## D. `commutant_scalar_aux` -/

/-- `hsq` cannot be deleted from `commutant_scalar_aux`: `E i = 0`. -/
theorem commutant_scalar_needs_hsq :
    ∃ (E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (X : Matrix (Fin 4) (Fin 4) ℂ),
      (∀ i j, i ≠ j → E i * E j + E j * E i = 0) ∧ (∀ i, X * E i = E i * X) ∧
        ¬ ∃ c : ℂ, X = c • 1 := by
  refine ⟨fun _ => 0, twisted 1 (-1) 1, fun i j _ => ?_, fun i => ?_, twisted_std_not_scalar⟩
  · show (0 : Matrix (Fin 4) (Fin 4) ℂ) * 0 + 0 * 0 = 0
    rw [mul_zero, add_zero]
  · show twisted 1 (-1) 1 * (0 : Matrix (Fin 4) (Fin 4) ℂ) = 0 * twisted 1 (-1) 1
    rw [mul_zero, zero_mul]

/-- `hac` cannot be deleted from `commutant_scalar_aux`: scalar `E i` with the right squares. -/
theorem commutant_scalar_needs_hac :
    ∃ (E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (X : Matrix (Fin 4) (Fin 4) ℂ),
      (∀ i, E i * E i = eta i • (1 : Matrix (Fin 4) (Fin 4) ℂ)) ∧ (∀ i, X * E i = E i * X) ∧
        ¬ ∃ c : ℂ, X = c • 1 := by
  refine ⟨![1, 1, 1, I • 1], twisted 1 (-1) 1, fun i => ?_, fun i => ?_, twisted_std_not_scalar⟩
  · fin_cases i
    · show (1 : Matrix (Fin 4) (Fin 4) ℂ) * 1 = eta 0 • 1
      rw [eta_zero, one_smul, mul_one]
    · show (1 : Matrix (Fin 4) (Fin 4) ℂ) * 1 = eta 1 • 1
      rw [eta_one, one_smul, mul_one]
    · show (1 : Matrix (Fin 4) (Fin 4) ℂ) * 1 = eta 2 • 1
      rw [eta_two, one_smul, mul_one]
    · show (I • (1 : Matrix (Fin 4) (Fin 4) ℂ)) * (I • 1) = eta 3 • 1
      rw [eta_three, smul_mul_assoc, mul_smul_comm, smul_smul, mul_one, Complex.I_mul_I]
  · fin_cases i
    · show twisted 1 (-1) 1 * (1 : Matrix (Fin 4) (Fin 4) ℂ) = 1 * twisted 1 (-1) 1
      rw [mul_one, one_mul]
    · show twisted 1 (-1) 1 * (1 : Matrix (Fin 4) (Fin 4) ℂ) = 1 * twisted 1 (-1) 1
      rw [mul_one, one_mul]
    · show twisted 1 (-1) 1 * (1 : Matrix (Fin 4) (Fin 4) ℂ) = 1 * twisted 1 (-1) 1
      rw [mul_one, one_mul]
    · show twisted 1 (-1) 1 * (I • (1 : Matrix (Fin 4) (Fin 4) ℂ)) = (I • 1) * twisted 1 (-1) 1
      rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

/-- Auxiliary: given `W ≠ 0` anticommuting with every `E i`, `E k * W` commutes with every
generator except `E k` and is not scalar. -/
theorem needs_each_aux {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    (hsq : ∀ i, E i * E i = eta i • (1 : Matrix (Fin 4) (Fin 4) ℂ))
    (hac : ∀ i j, i ≠ j → E i * E j + E j * E i = 0)
    {W : Matrix (Fin 4) (Fin 4) ℂ} (hW : ∀ i, W * E i = -(E i * W)) (hW0 : W ≠ 0) (k : Fin 4) :
    ∃ X : Matrix (Fin 4) (Fin 4) ℂ, (∀ i, i ≠ k → X * E i = E i * X) ∧
      ¬ ∃ c : ℂ, X = c • 1 := by
  have cancel : ∀ (i : Fin 4) (Y : Matrix (Fin 4) (Fin 4) ℂ), E i * Y = 0 → Y = 0 := by
    intro i Y hY
    have h1 : eta i • Y = 0 := by
      calc eta i • Y = (E i * E i) * Y := by rw [hsq i, smul_mul_assoc, one_mul]
        _ = E i * (E i * Y) := mul_assoc _ _ _
        _ = 0 := by rw [hY, mul_zero]
    exact (smul_eq_zero.mp h1).resolve_left (eta_ne_zero i)
  refine ⟨E k * W, fun i hik => ?_, ?_⟩
  · have hki : E k * E i = -(E i * E k) := eq_neg_of_add_eq_zero_left (hac k i (Ne.symm hik))
    calc E k * W * E i = E k * (W * E i) := mul_assoc _ _ _
      _ = -(E k * E i * W) := by rw [hW i, mul_neg, mul_assoc]
      _ = E i * (E k * W) := by rw [hki, neg_mul, neg_neg, mul_assoc]
  · rintro ⟨c, hc⟩
    have hanti : E k * W * E k = -(E k * (E k * W)) := by
      rw [mul_assoc, hW k, mul_neg]
    rw [hc, smul_mul_assoc, one_mul, mul_smul_comm, mul_one] at hanti
    have h2 : c • E k + c • E k = 0 := eq_neg_iff_add_eq_zero.mp hanti
    rw [← two_smul ℂ (c • E k)] at h2
    have hz : c • E k = 0 := (smul_eq_zero.mp h2).resolve_left two_ne_zero
    have hEk : E k ≠ 0 := by
      intro h0
      apply hW0
      apply cancel k
      rw [h0, zero_mul]
    have hc0 : c = 0 := (smul_eq_zero.mp hz).resolve_right hEk
    rw [hc0, zero_smul] at hc
    exact hW0 (cancel k W hc)

/-- **Every one of the four commutation hypotheses of `commutant_scalar_aux` is needed**, for every
Clifford set: for each `k` there is a non-scalar `X` commuting with `E i` for all `i ≠ k`. -/
theorem commutant_scalar_needs_each {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    (hsq : ∀ i, E i * E i = eta i • (1 : Matrix (Fin 4) (Fin 4) ℂ))
    (hac : ∀ i j, i ≠ j → E i * E j + E j * E i = 0) (k : Fin 4) :
    ∃ X : Matrix (Fin 4) (Fin 4) ℂ, (∀ i, i ≠ k → X * E i = E i * X) ∧
      ¬ ∃ c : ℂ, X = c • 1 := by
  have r10 : E 1 * E 0 = -(E 0 * E 1) := eq_neg_of_add_eq_zero_left (hac 1 0 (by decide))
  have r20 : E 2 * E 0 = -(E 0 * E 2) := eq_neg_of_add_eq_zero_left (hac 2 0 (by decide))
  have r30 : E 3 * E 0 = -(E 0 * E 3) := eq_neg_of_add_eq_zero_left (hac 3 0 (by decide))
  have r21 : E 2 * E 1 = -(E 1 * E 2) := eq_neg_of_add_eq_zero_left (hac 2 1 (by decide))
  have r31 : E 3 * E 1 = -(E 1 * E 3) := eq_neg_of_add_eq_zero_left (hac 3 1 (by decide))
  have r32 : E 3 * E 2 = -(E 2 * E 3) := eq_neg_of_add_eq_zero_left (hac 3 2 (by decide))
  have r10' := assoc_anti r10
  have r20' := assoc_anti r20
  have r30' := assoc_anti r30
  have r21' := assoc_anti r21
  have r31' := assoc_anti r31
  have r32' := assoc_anti r32
  have w0 : E 0 * (E 1 * (E 2 * E 3)) * E 0 = -(E 0 * (E 0 * (E 1 * (E 2 * E 3)))) := by
    simp only [mul_assoc, r30, r10', r20', mul_neg, neg_neg]
  have w1 : E 0 * (E 1 * (E 2 * E 3)) * E 1 = -(E 1 * (E 0 * (E 1 * (E 2 * E 3)))) := by
    simp only [mul_assoc, r31, r10', r21', mul_neg, neg_neg]
  have w2 : E 0 * (E 1 * (E 2 * E 3)) * E 2 = -(E 2 * (E 0 * (E 1 * (E 2 * E 3)))) := by
    simp only [mul_assoc, r32, r20', r21', mul_neg, neg_neg]
  have w3 : E 0 * (E 1 * (E 2 * E 3)) * E 3 = -(E 3 * (E 0 * (E 1 * (E 2 * E 3)))) := by
    simp only [mul_assoc, r30', r31', r32', mul_neg, neg_neg]
  have hW : ∀ i, E 0 * (E 1 * (E 2 * E 3)) * E i = -(E i * (E 0 * (E 1 * (E 2 * E 3)))) := by
    intro i
    fin_cases i
    · exact w0
    · exact w1
    · exact w2
    · exact w3
  have cancel : ∀ (i : Fin 4) (Y : Matrix (Fin 4) (Fin 4) ℂ), E i * Y = 0 → Y = 0 := by
    intro i Y hY
    have h1 : eta i • Y = 0 := by
      calc eta i • Y = (E i * E i) * Y := by rw [hsq i, smul_mul_assoc, one_mul]
        _ = E i * (E i * Y) := mul_assoc _ _ _
        _ = 0 := by rw [hY, mul_zero]
    exact (smul_eq_zero.mp h1).resolve_left (eta_ne_zero i)
  have hW0 : E 0 * (E 1 * (E 2 * E 3)) ≠ 0 := by
    intro h0
    have h3 : E 3 = 0 := cancel 2 _ (cancel 1 _ (cancel 0 _ h0))
    have h33 := hsq 3
    rw [h3, mul_zero] at h33
    exact (smul_eq_zero.mp h33.symm).elim (eta_ne_zero 3) one_ne_zero
  exact needs_each_aux hsq hac hW hW0 k

/-- A concrete control: a non-scalar `X` commuting with `canE 0, canE 1, canE 2`. -/
theorem commutant_scalar_three_generators :
    ∃ X : Matrix (Fin 4) (Fin 4) ℂ, X * canE 0 = canE 0 * X ∧ X * canE 1 = canE 1 * X ∧
      X * canE 2 = canE 2 * X ∧ ¬ ∃ c : ℂ, X = c • 1 := by
  obtain ⟨X, hX, hns⟩ := commutant_scalar_needs_each canE_clifford.2.1 canE_clifford.2.2 3
  exact ⟨X, hX 0 (by decide), hX 1 (by decide), hX 2 (by decide), hns⟩

/-! ## E. `exists_clifford_iff_of_ne_zero`, `exists_timelike_iff_of_ne_zero` -/

/-- `h₀ h₁` are superfluous in `exists_clifford_iff_of_ne_zero`. -/
theorem exists_clifford_iff_of_g (g₀ g₁ : ℝ) (g : ℂ) (hg : g ≠ 0) :
    (∃ E, IsCliffordFor (twisted g₀ g₁ g) E) ↔ g₀ * g₁ < 0 := by
  by_cases h₀ : g₀ = 0
  · subst h₀
    constructor
    · rintro ⟨E, hE⟩
      exact absurd (Matrix.det_eq_zero_of_row_eq_zero 0
        (fun j => by fin_cases j <;> simp [twisted]))
        (clifford_det_ne_zero hE (twisted_ne_zero_of_g hg))
    · intro h
      rw [zero_mul] at h
      exact absurd h (lt_irrefl 0)
  · by_cases h₁ : g₁ = 0
    · subst h₁
      constructor
      · rintro ⟨E, hE⟩
        exact absurd (Matrix.det_eq_zero_of_row_eq_zero 1
          (fun j => by fin_cases j <;> simp [twisted]))
          (clifford_det_ne_zero hE (twisted_ne_zero_of_g hg))
      · intro h
        rw [mul_zero] at h
        exact absurd h (lt_irrefl 0)
    · exact exists_clifford_iff_of_ne_zero g₀ g₁ g h₀ h₁ hg

/-- `hg` cannot be deleted from `exists_clifford_iff_of_ne_zero`: `diag(1, -1, 0, 0)` has opposite
signs at the real places and no Clifford set. -/
theorem exists_clifford_iff_needs_hg :
    ¬ ((∃ E, IsCliffordFor (twisted 1 (-1) 0) E) ↔ (1 : ℝ) * (-1) < 0) := by
  intro h
  obtain ⟨E, hE⟩ := h.mpr (by norm_num)
  have hne : twisted 1 (-1) 0 ≠ 0 := by
    intro h0
    have h00 := congrArg Complex.re (congrFun (congrFun h0 0) 0)
    simp at h00
  exact clifford_det_ne_zero hE hne
    (Matrix.det_eq_zero_of_row_eq_zero 2 (fun j => by fin_cases j <;> simp [twisted]))

/-- `h₀` and `h₁` cannot BOTH be deleted from `exists_timelike_iff_of_ne_zero`: for `g₀ = g₁ = 0`
(a nonzero form, `g = 1`) a self-adjoint square root of `-1` exists. -/
theorem exists_timelike_iff_needs_a_real_place :
    ¬ ((∃ E, IsSelfAdjointFor (twisted 0 0 1) E ∧ E * E = -1) ↔ (0 : ℝ) * 0 < 0) := by
  intro h
  have hex : ∃ E, IsSelfAdjointFor (twisted 0 0 1) E ∧ E * E = -1 := by
    refine ⟨!![I, 0, 0, 0; 0, I, 0, 0; 0, 0, I, 0; 0, 0, 0, -I], ?_, ?_⟩
    · unfold IsSelfAdjointFor
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [twisted, Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, Matrix.neg_apply]
  have := h.mp hex
  norm_num at this

/-! ## F. `torus_clifford_iff_of_det_ne_zero`, `isTwisted_iff_exists_twisted_aux` -/

theorem torus_comm_I (x : ℝ × ℝ × ℂ) :
    (D x)ᴴ * (I • twisted 1 (-1) 1) = (I • twisted 1 (-1) 1) * D x := by
  rw [mul_smul_comm, smul_mul_assoc, (torus_comm_iff_aux _).mpr (twisted_isTwisted 1 (-1) 1) x]

/-- `hdet` cannot be deleted from `torus_clifford_iff_of_det_ne_zero`: `G = 0`. -/
theorem torus_clifford_iff_needs_hdet :
    ∃ G : Matrix (Fin 4) (Fin 4) ℂ, Gᴴ = G ∧
      ¬ (((∀ x, (D x)ᴴ * G = G * D x) ∧ ∃ E, IsCliffordFor G E) ↔
        ∃ g₀ g₁ : ℝ, ∃ g : ℂ, G = twisted g₀ g₁ g ∧ g ≠ 0 ∧ g₀ * g₁ < 0) := by
  refine ⟨0, conjTranspose_zero, fun h => ?_⟩
  have hl : (∀ x, (D x)ᴴ * (0 : Matrix (Fin 4) (Fin 4) ℂ) = 0 * D x) ∧
      ∃ E, IsCliffordFor 0 E :=
    ⟨fun x => by rw [mul_zero, zero_mul], canE, canE_clifford_zero⟩
  obtain ⟨g₀, g₁, g, hG, hg, -⟩ := h.mp hl
  exact twisted_ne_zero_of_g hg hG.symm

/-- `hG` cannot be deleted from `torus_clifford_iff_of_det_ne_zero`: `G = I • twisted 1 (-1) 1`. -/
theorem torus_clifford_iff_needs_hG :
    ∃ G : Matrix (Fin 4) (Fin 4) ℂ, G.det ≠ 0 ∧
      ¬ (((∀ x, (D x)ᴴ * G = G * D x) ∧ ∃ E, IsCliffordFor G E) ↔
        ∃ g₀ g₁ : ℝ, ∃ g : ℂ, G = twisted g₀ g₁ g ∧ g ≠ 0 ∧ g₀ * g₁ < 0) := by
  refine ⟨I • twisted 1 (-1) 1, clifford_det_ne_zero canE_clifford_I I_tw_ne, fun h => ?_⟩
  obtain ⟨g₀, g₁, g, hG, -, -⟩ := h.mp ⟨torus_comm_I, canE, canE_clifford_I⟩
  have h00 := congrArg Complex.im (congrFun (congrFun hG 0) 0)
  simp at h00

/-- ... but `hdet` can be weakened to `G ≠ 0`. -/
theorem torus_clifford_iff_of_ne_zero {G : Matrix (Fin 4) (Fin 4) ℂ} (hG : Gᴴ = G)
    (hne : G ≠ 0) :
    ((∀ x, (D x)ᴴ * G = G * D x) ∧ ∃ E, IsCliffordFor G E) ↔
      ∃ g₀ g₁ : ℝ, ∃ g : ℂ, G = twisted g₀ g₁ g ∧ g ≠ 0 ∧ g₀ * g₁ < 0 := by
  constructor
  · rintro ⟨hcomm, E, hE⟩
    exact (torus_clifford_iff_of_det_ne_zero hG (clifford_det_ne_zero hE hne)).mp ⟨hcomm, E, hE⟩
  · rintro ⟨g₀, g₁, g, rfl, hg, hlt⟩
    obtain ⟨E, hE⟩ := (exists_clifford_iff_of_ne_zero g₀ g₁ g (left_ne_zero_of_mul hlt.ne)
      (right_ne_zero_of_mul hlt.ne) hg).mpr hlt
    exact (torus_clifford_iff_of_det_ne_zero hG (clifford_det_ne_zero hE hne)).mpr
      ⟨g₀, g₁, g, rfl, hg, hlt⟩

/-- `hG` cannot be deleted from `isTwisted_iff_exists_twisted_aux`. -/
theorem isTwisted_iff_exists_twisted_needs_hG :
    ∃ G : Matrix (Fin 4) (Fin 4) ℂ,
      ¬ (IsTwisted G ↔ ∃ g₀ g₁ : ℝ, ∃ g : ℂ, G = twisted g₀ g₁ g) := by
  refine ⟨I • twisted 1 (-1) 1, fun h => ?_⟩
  obtain ⟨g₀, g₁, g, hG⟩ := h.mp ((torus_comm_iff_aux _).mp torus_comm_I)
  have h00 := congrArg Complex.im (congrFun (congrFun hG 0) 0)
  simp at h00

/-- `twisted 1 1 1` is its own inverse. -/
theorem twisted_111_mul_self : twisted 1 1 1 * twisted 1 1 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [twisted, Matrix.mul_apply, Fin.sum_univ_four]

/-- The untwisted trace form is nondegenerate: with `twisted_hermitian`, the hypotheses `hG`,
`hdet` of `torus_clifford_iff_of_det_ne_zero` hold for it, and both sides are false
(`not_clifford_untwisted_aux`). -/
theorem untwisted_nondegenerate : (twisted 1 1 1).det ≠ 0 :=
  Matrix.det_ne_zero_of_right_inverse twisted_111_mul_self

/-! ## G. The quartic -/

/-- `x⁴ = x + 1` has a real root `≤ 0` and a real root `≥ 1` (so the hypothesis sets of
`quartic_roots_mul_neg` and `quartic_tick_clifford_of_ne_zero` are inhabited). -/
theorem quartic_real_roots :
    ∃ r₀ r₁ : ℝ, r₀ ^ 4 = r₀ + 1 ∧ r₁ ^ 4 = r₁ + 1 ∧ r₀ ≤ 0 ∧ 1 ≤ r₁ := by
  have hc : Continuous (fun x : ℝ => x ^ 4 - x - 1) := by fun_prop
  have h1 : (0 : ℝ) ∈
      Set.Icc ((fun x : ℝ => x ^ 4 - x - 1) 1) ((fun x : ℝ => x ^ 4 - x - 1) 2) :=
    Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩
  obtain ⟨r₁, hr₁, e₁⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hc.continuousOn h1
  have h0 : (0 : ℝ) ∈
      Set.Icc ((fun x : ℝ => x ^ 4 - x - 1) 0) ((fun x : ℝ => x ^ 4 - x - 1) (-1)) :=
    Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩
  obtain ⟨r₀, hr₀, e₀⟩ := intermediate_value_Icc' (by norm_num : (-1 : ℝ) ≤ 0) hc.continuousOn h0
  have e₀' : r₀ ^ 4 - r₀ - 1 = 0 := e₀
  have e₁' : r₁ ^ 4 - r₁ - 1 = 0 := e₁
  exact ⟨r₀, r₁, by linarith, by linarith, hr₀.2, hr₁.1⟩

theorem quartic_hyps_inhabited :
    ∃ r₀ r₁ : ℝ, r₀ ^ 4 = r₀ + 1 ∧ r₁ ^ 4 = r₁ + 1 ∧ r₀ ≠ r₁ := by
  obtain ⟨r₀, r₁, h₀, h₁, n, p⟩ := quartic_real_roots
  exact ⟨r₀, r₁, h₀, h₁, fun h => by linarith⟩

/-- `quartic_roots_mul_neg` forces at most two real roots; with `quartic_real_roots` there are
exactly two, so "the two real roots" in the prose is justified. -/
theorem quartic_at_most_two_real_roots {a b c : ℝ} (ha : a ^ 4 = a + 1) (hb : b ^ 4 = b + 1)
    (hc : c ^ 4 = c + 1) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) : False := by
  have h1 := quartic_roots_mul_neg ha hb hab
  have h2 := quartic_roots_mul_neg hb hc hbc
  have h3 := quartic_roots_mul_neg ha hc hac
  have h4 : 0 < a * b * (b * c) := mul_pos_of_neg_of_neg h1 h2
  have h5 : a * b * (b * c) * (a * c) < 0 := mul_neg_of_pos_of_neg h4 h3
  have h6 : a * b * (b * c) * (a * c) = (a * b * c) ^ 2 := by ring
  rw [h6] at h5
  exact absurd h5 (not_lt.mpr (sq_nonneg _))

/-- The quartic has a non-real root (the complex place): the complex-place entry of "the form
twisted by the root itself" exists.  With `quartic_tick_clifford_at_root` below this gives the
prose instance in full. -/
theorem quartic_nonreal_root : ∃ z : ℂ, z ^ 4 = z + 1 ∧ z.im ≠ 0 := by
  obtain ⟨r₀, r₁, h₀, h₁, n, p⟩ := quartic_real_roots
  have hne : r₀ ≠ r₁ := fun h => by linarith
  have hprod := quartic_roots_mul_neg h₀ h₁ hne
  have hsub : r₀ - r₁ ≠ 0 := sub_ne_zero.mpr hne
  have hS : (r₀ + r₁) * (r₀ ^ 2 + r₁ ^ 2) = 1 := by
    have hfac : (r₀ - r₁) * ((r₀ + r₁) * (r₀ ^ 2 + r₁ ^ 2) - 1) = 0 := by
      linear_combination h₀ - h₁
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hsub)
  have hP : r₀ * r₁ * (r₀ ^ 2 + r₀ * r₁ + r₁ ^ 2) = -1 := by
    have hfac : (r₀ - r₁) * (r₀ * r₁ * (r₀ ^ 2 + r₀ * r₁ + r₁ ^ 2) + 1) = 0 := by
      linear_combination r₁ * h₀ - r₀ * h₁
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hfac).resolve_left hsub)
  have hD : 0 < 3 * (r₀ + r₁) ^ 2 - 4 * (r₀ * r₁) := by nlinarith [sq_nonneg (r₀ + r₁)]
  obtain ⟨w, hw2, hwpos⟩ : ∃ w : ℝ, w ^ 2 = 3 * (r₀ + r₁) ^ 2 - 4 * (r₀ * r₁) ∧ 0 < w :=
    ⟨_, Real.sq_sqrt hD.le, Real.sqrt_pos.mpr hD⟩
  have hSc : ((r₀ : ℂ) + r₁) * ((r₀ : ℂ) ^ 2 + (r₁ : ℂ) ^ 2) = 1 := by exact_mod_cast hS
  have hPc : (r₀ : ℂ) * r₁ * ((r₀ : ℂ) ^ 2 + r₀ * r₁ + (r₁ : ℂ) ^ 2) = -1 := by
    exact_mod_cast hP
  have hwc : (w : ℂ) ^ 2 = 3 * ((r₀ : ℂ) + r₁) ^ 2 - 4 * (r₀ * r₁) := by exact_mod_cast hw2
  have hz : (-((r₀ : ℂ) + r₁) / 2 + (w : ℂ) / 2 * I) ^ 2 +
      ((r₀ : ℂ) + r₁) * (-((r₀ : ℂ) + r₁) / 2 + (w : ℂ) / 2 * I) +
      (((r₀ : ℂ) + r₁) ^ 2 - r₀ * r₁) = 0 := by
    linear_combination ((w : ℂ) ^ 2 / 4) * Complex.I_sq - (1 / 4) * hwc
  refine ⟨-((r₀ : ℂ) + r₁) / 2 + (w : ℂ) / 2 * I, ?_, ?_⟩
  · linear_combination ((-((r₀ : ℂ) + r₁) / 2 + (w : ℂ) / 2 * I) ^ 2 -
      ((r₀ : ℂ) + r₁) * (-((r₀ : ℂ) + r₁) / 2 + (w : ℂ) / 2 * I) + r₀ * r₁) * hz +
      (-((r₀ : ℂ) + r₁) / 2 + (w : ℂ) / 2 * I) * hSc - hPc
  · have him : (-((r₀ : ℂ) + r₁) / 2 + (w : ℂ) / 2 * I).im = w / 2 := by simp
    rw [him]
    exact (div_pos hwpos two_pos).ne'

/-- `hne` cannot be deleted from `quartic_roots_mul_neg`. -/
theorem quartic_roots_mul_neg_needs_hne :
    ∃ r₀ r₁ : ℝ, r₀ ^ 4 = r₀ + 1 ∧ r₁ ^ 4 = r₁ + 1 ∧ ¬ r₀ * r₁ < 0 := by
  obtain ⟨_, r, _, h, _, _⟩ := quartic_real_roots
  exact ⟨r, r, h, h, not_lt.mpr (mul_self_nonneg r)⟩

/-- `h₀` (symmetrically `h₁`) cannot be deleted from `quartic_roots_mul_neg`. -/
theorem quartic_roots_mul_neg_needs_h₀ :
    ∃ r₀ r₁ : ℝ, r₁ ^ 4 = r₁ + 1 ∧ r₀ ≠ r₁ ∧ ¬ r₀ * r₁ < 0 := by
  obtain ⟨_, r, _, h, _, p⟩ := quartic_real_roots
  have h1r : (1 : ℝ) ≠ r := by
    intro h1
    rw [← h1] at h
    norm_num at h
  exact ⟨1, r, h, h1r, fun hlt => by rw [one_mul] at hlt; linarith⟩

/-- `hg` cannot be deleted from `quartic_tick_clifford_of_ne_zero`. -/
theorem quartic_tick_clifford_needs_hg :
    ∃ r₀ r₁ : ℝ, r₀ ^ 4 = r₀ + 1 ∧ r₁ ^ 4 = r₁ + 1 ∧ r₀ ≠ r₁ ∧
      ¬ ∃ E, IsCliffordFor (twisted r₀ r₁ 0) E := by
  obtain ⟨r₀, r₁, h₀, h₁, n, p⟩ := quartic_real_roots
  refine ⟨r₀, r₁, h₀, h₁, fun h => by linarith, ?_⟩
  rintro ⟨E, hE⟩
  have hne : twisted r₀ r₁ 0 ≠ 0 := by
    intro h0
    have h11 : (r₁ : ℂ) = 0 := by simpa using congrFun (congrFun h0 1) 1
    have : r₁ = 0 := by exact_mod_cast h11
    linarith
  exact clifford_det_ne_zero hE hne
    (Matrix.det_eq_zero_of_row_eq_zero 2 (fun j => by fin_cases j <;> simp [twisted]))

/-- `hne` cannot be deleted from `quartic_tick_clifford_of_ne_zero`. -/
theorem quartic_tick_clifford_needs_hne :
    ∃ r : ℝ, r ^ 4 = r + 1 ∧ ¬ ∃ E, IsCliffordFor (twisted r r 1) E := by
  obtain ⟨_, r, _, h, _, p⟩ := quartic_real_roots
  refine ⟨r, h, fun hE => ?_⟩
  have hr : r ≠ 0 := fun h0 => by linarith
  have := (exists_clifford_iff_of_ne_zero r r 1 hr hr one_ne_zero).mp hE
  nlinarith [mul_self_nonneg r]

/-- `h₀` (symmetrically `h₁`) cannot be deleted from `quartic_tick_clifford_of_ne_zero`. -/
theorem quartic_tick_clifford_needs_h₀ :
    ∃ r₀ r₁ : ℝ, r₁ ^ 4 = r₁ + 1 ∧ r₀ ≠ r₁ ∧ ¬ ∃ E, IsCliffordFor (twisted r₀ r₁ 1) E := by
  obtain ⟨_, r, _, h, _, p⟩ := quartic_real_roots
  have h1r : (1 : ℝ) ≠ r := by
    intro h1
    rw [← h1] at h
    norm_num at h
  refine ⟨1, r, h, h1r, fun hE => ?_⟩
  have hr : r ≠ 0 := fun h0 => by linarith
  have := (exists_clifford_iff_of_ne_zero 1 r 1 one_ne_zero hr one_ne_zero).mp hE
  linarith

/-- The instance the prose describes: the complex-place entry is itself a root of the quartic.
(`quartic_tick_clifford_of_ne_zero` is stated for an arbitrary `g ≠ 0`; a root is automatically
nonzero.) -/
theorem quartic_tick_clifford_at_root {r₀ r₁ : ℝ} (h₀ : r₀ ^ 4 = r₀ + 1) (h₁ : r₁ ^ 4 = r₁ + 1)
    (hne : r₀ ≠ r₁) {z : ℂ} (hz : z ^ 4 = z + 1) : ∃ E, IsCliffordFor (twisted r₀ r₁ z) E :=
  quartic_tick_clifford_of_ne_zero h₀ h₁ hne (by
    rintro rfl
    norm_num at hz)

/-- Non-vacuity of `quartic_tick_clifford_at_root`: two distinct real roots and a non-real complex
root exist (`quartic_real_roots` and `quartic_nonreal_root` in one statement). -/
theorem exists_quartic_roots_aux :
    ∃ r₀ r₁ : ℝ, ∃ z : ℂ,
      r₀ ^ 4 = r₀ + 1 ∧ r₁ ^ 4 = r₁ + 1 ∧ r₀ ≠ r₁ ∧ z ^ 4 = z + 1 ∧ z.im ≠ 0 := by
  obtain ⟨r₀, r₁, h₀, h₁, n, p⟩ := quartic_real_roots
  obtain ⟨z, hz, him⟩ := quartic_nonreal_root
  exact ⟨r₀, r₁, z, h₀, h₁, fun h => by linarith, hz, him⟩

/-! ## G'. `exists_timelike_iff_of_ne_zero`: one of `h₀`, `h₁` suffices -/

/-- The form `diag(0, g₁, 0, 0)` on any vector. -/
theorem form_re_g0 {g₁ : ℝ} {u : Fin 4 → ℂ} :
    (star u ⬝ᵥ (twisted 0 g₁ 0 *ᵥ u)).re = g₁ * normSq (u 1) := by
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four, twisted, Complex.normSq_apply]
  ring

/-- No self-adjoint square root of `-1` for `twisted 0 g₁ g`, `g₁ > 0` (any `g`). -/
theorem no_timelike_zero_pos {g₁ : ℝ} {g : ℂ} (h₁ : 0 < g₁)
    {E : Matrix (Fin 4) (Fin 4) ℂ} (hsa : IsSelfAdjointFor (twisted 0 g₁ g) E)
    (hsq : E * E = -1) : False := by
  by_cases hg : g = 0
  · subst hg
    have h2 := congrArg Complex.re (form_neg_of_timelike hsa hsq ![0, 1, 0, 0])
    rw [Complex.neg_re, form_re_g0, form_re_g0] at h2
    have h2' : g₁ * normSq ((E *ᵥ ![0, 1, 0, 0]) 1) = -(g₁ * normSq (1 : ℂ)) := h2
    rw [Complex.normSq_one] at h2'
    have n := mul_nonneg h₁.le (Complex.normSq_nonneg ((E *ᵥ ![0, 1, 0, 0]) 1))
    linarith
  · have key : ∀ x : Fin 4 → ℂ, x 0 = 0 → x 2 = g * x 3 →
        (E 2 1 - g * E 3 1) * x 1 + ((E 2 2 - g * E 3 2) * g + (E 2 3 - g * E 3 3)) * x 3 = 0 →
        g₁ * normSq (x 1) + 2 * normSq g * normSq (x 3) ≤ 0 := by
      intro x hx0 hx2 hab
      have hu : (E *ᵥ x) 2 = g * (E *ᵥ x) 3 := by
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
        linear_combination hab + (E 2 0 - g * E 3 0) * hx0 + (E 2 2 - g * E 3 2) * hx2
      have hxr := form_re (g₀ := 0) (g₁ := g₁) hx2
      have hur := form_re (g₀ := 0) (g₁ := g₁) hu
      have h2 := congrArg Complex.re (form_neg_of_timelike hsa hsq x)
      rw [Complex.neg_re, hur, hxr] at h2
      simp only [zero_mul, zero_add] at h2
      have n1 := mul_nonneg h₁.le (Complex.normSq_nonneg ((E *ᵥ x) 1))
      have n3 := mul_nonneg (mul_nonneg (zero_le_two (α := ℝ)) (Complex.normSq_nonneg g))
        (Complex.normSq_nonneg ((E *ᵥ x) 3))
      linarith
    by_cases hb : E 2 1 - g * E 3 1 = 0 ∧ (E 2 2 - g * E 3 2) * g + (E 2 3 - g * E 3 3) = 0
    · have h := key ![0, 1, 0, 0] rfl (by
        show (0 : ℂ) = g * 0
        rw [mul_zero]) (by
        show (E 2 1 - g * E 3 1) * 1 + ((E 2 2 - g * E 3 2) * g + (E 2 3 - g * E 3 3)) * 0 = 0
        rw [hb.1]
        ring)
      have h' : g₁ * normSq (1 : ℂ) + 2 * normSq g * normSq (0 : ℂ) ≤ 0 := h
      rw [Complex.normSq_one, Complex.normSq_zero] at h'
      linarith
    · apply hb
      have h := key ![0, (E 2 2 - g * E 3 2) * g + (E 2 3 - g * E 3 3),
          g * (-(E 2 1 - g * E 3 1)), -(E 2 1 - g * E 3 1)] rfl rfl (by
        show (E 2 1 - g * E 3 1) * ((E 2 2 - g * E 3 2) * g + (E 2 3 - g * E 3 3)) +
          ((E 2 2 - g * E 3 2) * g + (E 2 3 - g * E 3 3)) * (-(E 2 1 - g * E 3 1)) = 0
        ring)
      have h' : g₁ * normSq ((E 2 2 - g * E 3 2) * g + (E 2 3 - g * E 3 3)) +
          2 * normSq g * normSq (-(E 2 1 - g * E 3 1)) ≤ 0 := h
      have a := mul_nonneg h₁.le
        (Complex.normSq_nonneg ((E 2 2 - g * E 3 2) * g + (E 2 3 - g * E 3 3)))
      have b := mul_nonneg (mul_nonneg (zero_le_two (α := ℝ)) (Complex.normSq_nonneg g))
        (Complex.normSq_nonneg (-(E 2 1 - g * E 3 1)))
      have ha : g₁ * normSq ((E 2 2 - g * E 3 2) * g + (E 2 3 - g * E 3 3)) = 0 := by linarith
      have hb' : 2 * normSq g * normSq (-(E 2 1 - g * E 3 1)) = 0 := by linarith
      have hγ := Complex.normSq_eq_zero.mp ((mul_eq_zero.mp ha).resolve_left h₁.ne')
      have hgn : (2 : ℝ) * normSq g ≠ 0 :=
        mul_ne_zero two_ne_zero (fun h0 => hg (Complex.normSq_eq_zero.mp h0))
      have hβ := neg_eq_zero.mp
        (Complex.normSq_eq_zero.mp ((mul_eq_zero.mp hb').resolve_left hgn))
      exact ⟨hβ, hγ⟩

theorem no_timelike_zero_left {g₁ : ℝ} {g : ℂ} (h₁ : g₁ ≠ 0)
    {E : Matrix (Fin 4) (Fin 4) ℂ} (hsa : IsSelfAdjointFor (twisted 0 g₁ g) E)
    (hsq : E * E = -1) : False := by
  rcases h₁.lt_or_gt with n | p
  · have h := selfAdjoint_twisted_neg hsa
    rw [neg_zero] at h
    exact no_timelike_zero_pos (neg_pos.mpr n) h hsq
  · exact no_timelike_zero_pos p hsa hsq

theorem no_timelike_zero_right {g₀ : ℝ} {g : ℂ} (h₀ : g₀ ≠ 0)
    {E : Matrix (Fin 4) (Fin 4) ℂ} (hsa : IsSelfAdjointFor (twisted g₀ 0 g) E)
    (hsq : E * E = -1) : False := by
  have hsa' : IsSelfAdjointFor (twisted 0 g₀ g) (swapMat * E * swapMat) :=
    selfAdjoint_conj (swapMat_congr 0 g₀ g) swapMat_mul hsa
  have hsq' : swapMat * E * swapMat * (swapMat * E * swapMat) = -1 := by
    rw [conj_mul_conj swapMat_mul, hsq, mul_neg, mul_one, neg_mul, swapMat_mul]
  exact no_timelike_zero_left h₀ hsa' hsq'

/-- `exists_timelike_iff_of_ne_zero` with `h₀ ∧ h₁` weakened to `h₀ ∨ h₁`: each of the two
hypotheses is individually superfluous (only `g₀ = g₁ = 0` fails, see
`exists_timelike_iff_needs_a_real_place`). -/
theorem exists_timelike_iff_of_or (g₀ g₁ : ℝ) (g : ℂ) (h : g₀ ≠ 0 ∨ g₁ ≠ 0) :
    (∃ E, IsSelfAdjointFor (twisted g₀ g₁ g) E ∧ E * E = -1) ↔ g₀ * g₁ < 0 := by
  by_cases h₀ : g₀ = 0
  · subst h₀
    have h₁ : g₁ ≠ 0 := h.resolve_left (fun hn => hn rfl)
    constructor
    · rintro ⟨E, hsa, hsq⟩
      exact (no_timelike_zero_left h₁ hsa hsq).elim
    · intro hlt
      rw [zero_mul] at hlt
      exact absurd hlt (lt_irrefl 0)
  · by_cases h₁ : g₁ = 0
    · subst h₁
      constructor
      · rintro ⟨E, hsa, hsq⟩
        exact (no_timelike_zero_right h₀ hsa hsq).elim
      · intro hlt
        rw [mul_zero] at hlt
        exact absurd hlt (lt_irrefl 0)
    · exact exists_timelike_iff_of_ne_zero g₀ g₁ g h₀ h₁

/-! ## G''. `torus_comm_iff_aux`: one generic torus element suffices -/

/-- `torus_comm_iff_aux` quantifies over all of `ℝ × ℝ × ℂ`.  A single element with distinct real
coordinates and non-real complex coordinate (e.g. the image of a primitive element of the field)
already forces the twisted pattern. -/
theorem torus_comm_iff_single {x : ℝ × ℝ × ℂ} (h01 : x.1 ≠ x.2.1) (him : x.2.2.im ≠ 0)
    (G : Matrix (Fin 4) (Fin 4) ℂ) : (D x)ᴴ * G = G * D x ↔ IsTwisted G := by
  constructor
  · intro h
    have h' := (diag_comm_iff (dvec x) G).mp h
    have key : ∀ i j, star (dvec x i) - dvec x j ≠ 0 → G i j = 0 :=
      fun i j hne => (mul_eq_zero.mp (h' i j)).resolve_left hne
    refine ⟨key 0 1 ?_, key 0 2 ?_, key 0 3 ?_, key 1 0 ?_, key 1 2 ?_, key 1 3 ?_,
      key 2 0 ?_, key 2 1 ?_, key 2 2 ?_, key 3 0 ?_, key 3 1 ?_, key 3 3 ?_⟩
    all_goals
      intro h0
      have hr := congrArg Complex.re h0
      have hi := congrArg Complex.im h0
      simp at hr hi
      first
        | exact h01 (by linarith)
        | exact him (by linarith)
  · intro hT
    exact (torus_comm_iff_aux G).mpr hT x

/-! ## H. Definition checks -/

/-- `IsSelfAdjointFor G E` is self-adjointness for the sesquilinear form `(x, y) ↦ x* G y`. -/
theorem selfAdjoint_form {G E : Matrix (Fin 4) (Fin 4) ℂ} (h : IsSelfAdjointFor G E)
    (x y : Fin 4 → ℂ) : star (E *ᵥ x) ⬝ᵥ (G *ᵥ y) = star x ⬝ᵥ (G *ᵥ (E *ᵥ y)) := by
  have h' : Eᴴ * G = G * E := h
  calc star (E *ᵥ x) ⬝ᵥ (G *ᵥ y) = (star x ᵥ* Eᴴ) ⬝ᵥ (G *ᵥ y) := by rw [star_mulVec]
    _ = star x ⬝ᵥ (Eᴴ *ᵥ (G *ᵥ y)) := (dotProduct_mulVec _ _ _).symm
    _ = star x ⬝ᵥ (G *ᵥ (E *ᵥ y)) := by rw [mulVec_mulVec, h', ← mulVec_mulVec]

theorem eta_values : eta 0 = 1 ∧ eta 1 = 1 ∧ eta 2 = 1 ∧ eta 3 = -1 :=
  ⟨eta_zero, eta_one, eta_two, eta_three⟩

/-- `-1` in `E * E = -1` is minus the identity matrix. -/
theorem neg_one_entries (i j : Fin 4) :
    (-1 : Matrix (Fin 4) (Fin 4) ℂ) i j = if i = j then -1 else 0 := by
  rw [Matrix.neg_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- `ᴴ` is the conjugate transpose. -/
theorem conjTranspose_entry (M : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin 4) :
    Mᴴ i j = (starRingEnd ℂ) (M j i) := rfl

end

end TwistedClifford
