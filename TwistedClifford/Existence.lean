module

public import TwistedClifford.Torus

@[expose] public section

/-!
# Existence of Clifford sets for the twisted form

* `canE_clifford` — an explicit Clifford set for `twisted 1 (-1) 1`.
* `clifford_conj` — transport of a Clifford set along a congruence `Sᴴ * G * S = G'`.
* `exists_clifford_of_pos_neg`, `exists_clifford_of_neg_pos` — a Clifford set for
  `twisted g₀ g₁ g` whenever `g ≠ 0` and `g₀`, `g₁` have opposite signs.
* `exists_timelike_of_mul_neg` — a self-adjoint square root of `-1` for `twisted g₀ g₁ g`
  whenever `g₀ * g₁ < 0` (any `g`, including `g = 0`).
-/

open Matrix Complex

namespace TwistedClifford

set_option linter.unusedSimpArgs false

noncomputable section

/-! ### The signs -/

theorem eta_zero : eta 0 = 1 := by simp [eta]
theorem eta_one : eta 1 = 1 := by simp [eta]
theorem eta_two : eta 2 = 1 := by simp [eta]
theorem eta_three : eta 3 = -1 := by simp [eta]

/-! ### The canonical Clifford set for `twisted 1 (-1) 1` -/

def canE0 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 1/2, 1; 0, 0, -1/2, 1; 1, -1, 0, 0; 1/2, 1/2, 0, 0]

def canE1 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, -I/2, -I; 0, 0, I/2, -I; I, -I, 0, 0; I/2, I/2, 0, 0]

def canE2 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![5/4, -3/4, 0, 0; 3/4, -5/4, 0, 0; 0, 0, 0, -1; 0, 0, -1, 0]

def canE3 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![3/4, -5/4, 0, 0; 5/4, -3/4, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0]

theorem canE0_sa : IsSelfAdjointFor (twisted 1 (-1) 1) canE0 := by
  unfold IsSelfAdjointFor
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [canE0, twisted, Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply,
      Complex.conj_ofNat, Complex.ext_iff] <;>
    norm_num

theorem canE1_sa : IsSelfAdjointFor (twisted 1 (-1) 1) canE1 := by
  unfold IsSelfAdjointFor
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [canE1, twisted, Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply,
      Complex.conj_ofNat, Complex.ext_iff] <;>
    norm_num

theorem canE2_sa : IsSelfAdjointFor (twisted 1 (-1) 1) canE2 := by
  unfold IsSelfAdjointFor
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [canE2, twisted, Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply,
      Complex.conj_ofNat, Complex.ext_iff] <;>
    norm_num

theorem canE3_sa : IsSelfAdjointFor (twisted 1 (-1) 1) canE3 := by
  unfold IsSelfAdjointFor
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [canE3, twisted, Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply,
      Complex.conj_ofNat, Complex.ext_iff] <;>
    norm_num

theorem canE0_sq : canE0 * canE0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [canE0, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply, Complex.ext_iff] <;>
    norm_num

theorem canE1_sq : canE1 * canE1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [canE1, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply, Complex.ext_iff] <;>
    norm_num

theorem canE2_sq : canE2 * canE2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [canE2, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply, Complex.ext_iff] <;>
    norm_num

theorem canE3_sq : canE3 * canE3 = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [canE3, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply, Matrix.neg_apply,
      Complex.ext_iff] <;>
    norm_num

theorem canE_01 : canE0 * canE1 + canE1 * canE0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [canE0, canE1, Matrix.mul_apply, Fin.sum_univ_four, Complex.ext_iff] <;>
    norm_num

theorem canE_02 : canE0 * canE2 + canE2 * canE0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [canE0, canE2, Matrix.mul_apply, Fin.sum_univ_four, Complex.ext_iff] <;>
    norm_num

theorem canE_03 : canE0 * canE3 + canE3 * canE0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [canE0, canE3, Matrix.mul_apply, Fin.sum_univ_four, Complex.ext_iff] <;>
    norm_num

theorem canE_12 : canE1 * canE2 + canE2 * canE1 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [canE1, canE2, Matrix.mul_apply, Fin.sum_univ_four, Complex.ext_iff] <;>
    norm_num

theorem canE_13 : canE1 * canE3 + canE3 * canE1 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [canE1, canE3, Matrix.mul_apply, Fin.sum_univ_four, Complex.ext_iff] <;>
    norm_num

theorem canE_23 : canE2 * canE3 + canE3 * canE2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [canE2, canE3, Matrix.mul_apply, Fin.sum_univ_four, Complex.ext_iff] <;>
    norm_num

theorem canE_10 : canE1 * canE0 + canE0 * canE1 = 0 := by rw [add_comm]; exact canE_01
theorem canE_20 : canE2 * canE0 + canE0 * canE2 = 0 := by rw [add_comm]; exact canE_02
theorem canE_30 : canE3 * canE0 + canE0 * canE3 = 0 := by rw [add_comm]; exact canE_03
theorem canE_21 : canE2 * canE1 + canE1 * canE2 = 0 := by rw [add_comm]; exact canE_12
theorem canE_31 : canE3 * canE1 + canE1 * canE3 = 0 := by rw [add_comm]; exact canE_13
theorem canE_32 : canE3 * canE2 + canE2 * canE3 = 0 := by rw [add_comm]; exact canE_23

/-- The canonical Clifford set. -/
def canE : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ := ![canE0, canE1, canE2, canE3]

theorem canE_clifford : IsCliffordFor (twisted 1 (-1) 1) canE := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact canE0_sa
    · exact canE1_sa
    · exact canE2_sa
    · exact canE3_sa
  · intro i
    fin_cases i
    · show canE0 * canE0 = eta 0 • (1 : Matrix (Fin 4) (Fin 4) ℂ)
      rw [canE0_sq, eta_zero, one_smul]
    · show canE1 * canE1 = eta 1 • (1 : Matrix (Fin 4) (Fin 4) ℂ)
      rw [canE1_sq, eta_one, one_smul]
    · show canE2 * canE2 = eta 2 • (1 : Matrix (Fin 4) (Fin 4) ℂ)
      rw [canE2_sq, eta_two, one_smul]
    · show canE3 * canE3 = eta 3 • (1 : Matrix (Fin 4) (Fin 4) ℂ)
      rw [canE3_sq, eta_three, neg_smul, one_smul]
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact canE_01
    · exact canE_02
    · exact canE_03
    · exact canE_10
    · exact absurd rfl hij
    · exact canE_12
    · exact canE_13
    · exact canE_20
    · exact canE_21
    · exact absurd rfl hij
    · exact canE_23
    · exact canE_30
    · exact canE_31
    · exact canE_32
    · exact absurd rfl hij

/-! ### Transport along a congruence -/

theorem conj_mul_conj {S T : Matrix (Fin 4) (Fin 4) ℂ} (hTS : T * S = 1)
    (A B : Matrix (Fin 4) (Fin 4) ℂ) : S * A * T * (S * B * T) = S * (A * B) * T := by
  calc S * A * T * (S * B * T) = S * A * (T * S) * B * T := by simp only [Matrix.mul_assoc]
    _ = S * (A * B) * T := by
      rw [hTS]; simp only [Matrix.mul_assoc, Matrix.mul_one, Matrix.one_mul]

/-- If `Sᴴ * G * S = G'` and `S * T = 1`, a `G'`-self-adjoint `E` gives the `G`-self-adjoint
`S * E * T`. -/
theorem selfAdjoint_conj {G G' S T E : Matrix (Fin 4) (Fin 4) ℂ} (hS : Sᴴ * G * S = G')
    (hST : S * T = 1) (hE : IsSelfAdjointFor G' E) : IsSelfAdjointFor G (S * E * T) := by
  have hTS' : Tᴴ * Sᴴ = 1 := by rw [← conjTranspose_mul, hST, conjTranspose_one]
  have h1 : Sᴴ * G = G' * T := by
    calc Sᴴ * G = Sᴴ * G * (S * T) := by rw [hST, Matrix.mul_one]
      _ = G' * T := by rw [← hS]; simp only [Matrix.mul_assoc]
  have h2 : G * S = Tᴴ * G' := by
    calc G * S = Tᴴ * Sᴴ * (G * S) := by rw [hTS', Matrix.one_mul]
      _ = Tᴴ * G' := by rw [← hS]; simp only [Matrix.mul_assoc]
  have hE' : Eᴴ * G' = G' * E := hE
  show (S * E * T)ᴴ * G = G * (S * E * T)
  calc (S * E * T)ᴴ * G = Tᴴ * Eᴴ * (Sᴴ * G) := by
        rw [conjTranspose_mul, conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = Tᴴ * (Eᴴ * G') * T := by rw [h1]; simp only [Matrix.mul_assoc]
    _ = Tᴴ * G' * E * T := by rw [hE']; simp only [Matrix.mul_assoc]
    _ = G * (S * E * T) := by rw [← h2]; simp only [Matrix.mul_assoc]

/-- Transport of a Clifford set along a congruence `Sᴴ * G * S = G'` with `S` invertible. -/
theorem clifford_conj {G G' S T : Matrix (Fin 4) (Fin 4) ℂ}
    {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (hS : Sᴴ * G * S = G') (hST : S * T = 1)
    (hTS : T * S = 1) (h : IsCliffordFor G' E) : IsCliffordFor G (fun i => S * E i * T) := by
  obtain ⟨hsa, hsq, hac⟩ := h
  refine ⟨fun i => selfAdjoint_conj hS hST (hsa i), fun i => ?_, fun i j hij => ?_⟩
  · show S * E i * T * (S * E i * T) = eta i • (1 : Matrix (Fin 4) (Fin 4) ℂ)
    rw [conj_mul_conj hTS, hsq i, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hST]
  · show S * E i * T * (S * E j * T) + S * E j * T * (S * E i * T) = 0
    rw [conj_mul_conj hTS, conj_mul_conj hTS, ← Matrix.add_mul, ← Matrix.mul_add, hac i j hij,
      Matrix.mul_zero, Matrix.zero_mul]

/-! ### Rescaling and swapping the real places -/

/-- Diagonal rescaling `diag(s₀, s₁, 1, s)`. -/
def scaleMat (s₀ s₁ : ℝ) (s : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![(s₀ : ℂ), 0, 0, 0; 0, (s₁ : ℂ), 0, 0; 0, 0, 1, 0; 0, 0, 0, s]

theorem scaleMat_congr {g₀ g₁ s₀ s₁ : ℝ} {g s : ℂ} (h0 : s₀ * g₀ * s₀ = 1)
    (h1 : s₁ * g₁ * s₁ = -1) (h3 : g * s = 1) :
    (scaleMat s₀ s₁ s)ᴴ * twisted g₀ g₁ g * scaleMat s₀ s₁ s = twisted 1 (-1) 1 := by
  have h0c : (s₀ : ℂ) * (g₀ : ℂ) * (s₀ : ℂ) = 1 := by exact_mod_cast h0
  have h1c : (s₁ : ℂ) * (g₁ : ℂ) * (s₁ : ℂ) = -1 := by exact_mod_cast h1
  have h3c : (starRingEnd ℂ) s * (starRingEnd ℂ) g = 1 := by
    rw [← map_mul (starRingEnd ℂ) s g, mul_comm s g, h3, map_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [scaleMat, twisted, Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply] <;>
    (first
      | linear_combination h0c
      | linear_combination h1c
      | linear_combination h3
      | linear_combination h3c)

theorem scaleMat_mul {s₀ s₁ t₀ t₁ : ℝ} {s t : ℂ} (h0 : s₀ * t₀ = 1) (h1 : s₁ * t₁ = 1)
    (h3 : s * t = 1) : scaleMat s₀ s₁ s * scaleMat t₀ t₁ t = 1 := by
  have h0c : (s₀ : ℂ) * (t₀ : ℂ) = 1 := by exact_mod_cast h0
  have h1c : (s₁ : ℂ) * (t₁ : ℂ) = 1 := by exact_mod_cast h1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [scaleMat, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply] <;>
    (first
      | linear_combination h0c
      | linear_combination h1c
      | linear_combination h3)

/-- The permutation matrix swapping the two real places. -/
def swapMat : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

theorem swapMat_congr (g₀ g₁ : ℝ) (g : ℂ) :
    swapMatᴴ * twisted g₀ g₁ g * swapMat = twisted g₁ g₀ g := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [swapMat, twisted, Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply]

theorem swapMat_mul : swapMat * swapMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [swapMat, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]

/-! ### Existence for opposite signs at the real places -/

theorem exists_clifford_of_pos_neg {g₀ g₁ : ℝ} {g : ℂ} (h₀ : 0 < g₀) (h₁ : g₁ < 0)
    (hg : g ≠ 0) : ∃ E, IsCliffordFor (twisted g₀ g₁ g) E := by
  obtain ⟨a, ha, rfl⟩ : ∃ a : ℝ, a ≠ 0 ∧ a * a = g₀ :=
    ⟨Real.sqrt g₀, (Real.sqrt_pos.mpr h₀).ne', Real.mul_self_sqrt h₀.le⟩
  obtain ⟨b, hb, hb2⟩ : ∃ b : ℝ, b ≠ 0 ∧ b * b = -g₁ :=
    ⟨Real.sqrt (-g₁), (Real.sqrt_pos.mpr (neg_pos.mpr h₁)).ne',
      Real.mul_self_sqrt (neg_pos.mpr h₁).le⟩
  obtain rfl : g₁ = -(b * b) := by linarith
  refine ⟨fun i => scaleMat a⁻¹ b⁻¹ g⁻¹ * canE i * scaleMat a b g,
    clifford_conj (scaleMat_congr ?_ ?_ ?_) (scaleMat_mul ?_ ?_ ?_) (scaleMat_mul ?_ ?_ ?_)
      canE_clifford⟩
  · rw [show a⁻¹ * (a * a) * a⁻¹ = (a⁻¹ * a) * (a * a⁻¹) by ring, inv_mul_cancel₀ ha,
      mul_inv_cancel₀ ha, mul_one]
  · rw [show b⁻¹ * -(b * b) * b⁻¹ = -((b⁻¹ * b) * (b * b⁻¹)) by ring, inv_mul_cancel₀ hb,
      mul_inv_cancel₀ hb, mul_one]
  · exact mul_inv_cancel₀ hg
  · exact inv_mul_cancel₀ ha
  · exact inv_mul_cancel₀ hb
  · exact inv_mul_cancel₀ hg
  · exact mul_inv_cancel₀ ha
  · exact mul_inv_cancel₀ hb
  · exact mul_inv_cancel₀ hg

theorem exists_clifford_of_neg_pos {g₀ g₁ : ℝ} {g : ℂ} (h₀ : g₀ < 0) (h₁ : 0 < g₁)
    (hg : g ≠ 0) : ∃ E, IsCliffordFor (twisted g₀ g₁ g) E := by
  obtain ⟨E, hE⟩ := exists_clifford_of_pos_neg h₁ h₀ hg
  exact ⟨fun i => swapMat * E i * swapMat,
    clifford_conj (swapMat_congr g₀ g₁ g) swapMat_mul swapMat_mul hE⟩

/-! ### A self-adjoint square root of `-1` (no hypothesis on `g`) -/

/-- `[[0, b], [c, 0]] ⊕ diag(I, -I)`. -/
def timelikeMat (b c : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, (b : ℂ), 0, 0; (c : ℂ), 0, 0, 0; 0, 0, I, 0; 0, 0, 0, -I]

theorem timelikeMat_sa {g₀ g₁ b c : ℝ} (g : ℂ) (h : c * g₁ = g₀ * b) :
    IsSelfAdjointFor (twisted g₀ g₁ g) (timelikeMat b c) := by
  have hc : (c : ℂ) * (g₁ : ℂ) = (g₀ : ℂ) * (b : ℂ) := by exact_mod_cast h
  unfold IsSelfAdjointFor
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [timelikeMat, twisted, Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply] <;>
    (first
      | ring1
      | linear_combination hc
      | linear_combination -hc)

theorem timelikeMat_sq {b c : ℝ} (h : b * c = -1) : timelikeMat b c * timelikeMat b c = -1 := by
  have hbc : (b : ℂ) * (c : ℂ) = -1 := by exact_mod_cast h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [timelikeMat, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply,
      Matrix.neg_apply] <;>
    (first
      | ring1
      | linear_combination hbc)

theorem exists_timelike_of_mul_neg {g₀ g₁ : ℝ} (g : ℂ) (h₀ : g₀ ≠ 0) (h₁ : g₁ ≠ 0)
    (h : g₀ * g₁ < 0) : ∃ E, IsSelfAdjointFor (twisted g₀ g₁ g) E ∧ E * E = -1 := by
  have hr : Real.sqrt (-(g₀ * g₁)) * Real.sqrt (-(g₀ * g₁)) = -(g₀ * g₁) :=
    Real.mul_self_sqrt (by linarith)
  refine ⟨timelikeMat (Real.sqrt (-(g₀ * g₁)) / g₀) (Real.sqrt (-(g₀ * g₁)) / g₁),
    timelikeMat_sa g ?_, timelikeMat_sq ?_⟩
  · rw [div_mul_cancel₀ _ h₁, mul_div_cancel₀ _ h₀]
  · rw [div_mul_div_comm, hr, neg_div, div_self (mul_ne_zero h₀ h₁)]

end

end TwistedClifford
