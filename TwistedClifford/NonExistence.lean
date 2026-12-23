module

public import TwistedClifford.Torus

@[expose] public section

/-!
# Non-existence of a self-adjoint square root of `-1` for equal signs at the real places

If `g₀, g₁ > 0`, no `E` with `Eᴴ * G = G * E` and `E * E = -1` exists for `G = twisted g₀ g₁ g`
(any `g`, including `g = 0`): `H(Ex, Ex) = -H(x, x)`, and a vector `x` in the span of the two
real places can be chosen with `(Ex)₂ = g (Ex)₃`, which makes `H(Ex, Ex)` have non-negative real
part while `-H(x, x)` is strictly negative.
-/

open Matrix Complex

namespace TwistedClifford

noncomputable section

/-- A `G`-self-adjoint `E` with `E * E = -1` reverses the sign of the form. -/
theorem form_neg_of_timelike {G E : Matrix (Fin 4) (Fin 4) ℂ} (hsa : IsSelfAdjointFor G E)
    (hsq : E * E = -1) (x : Fin 4 → ℂ) :
    star (E *ᵥ x) ⬝ᵥ (G *ᵥ (E *ᵥ x)) = -(star x ⬝ᵥ (G *ᵥ x)) := by
  have hsa' : Eᴴ * G = G * E := hsa
  have hM : Eᴴ * (G * E) = -G := by
    rw [← Matrix.mul_assoc, hsa', Matrix.mul_assoc, hsq, Matrix.mul_neg, Matrix.mul_one]
  calc star (E *ᵥ x) ⬝ᵥ (G *ᵥ (E *ᵥ x))
      = (star x ᵥ* Eᴴ) ⬝ᵥ (G *ᵥ (E *ᵥ x)) := by rw [star_mulVec]
    _ = star x ⬝ᵥ (Eᴴ *ᵥ (G *ᵥ (E *ᵥ x))) := (dotProduct_mulVec _ _ _).symm
    _ = star x ⬝ᵥ ((Eᴴ * (G * E)) *ᵥ x) := by
      rw [mulVec_mulVec x G E, mulVec_mulVec x Eᴴ (G * E)]
    _ = -(star x ⬝ᵥ (G *ᵥ x)) := by rw [hM, neg_mulVec, dotProduct_neg]

/-- The real part of the twisted form on a vector with `u₂ = g u₃`. -/
theorem form_re {g₀ g₁ : ℝ} {g : ℂ} {u : Fin 4 → ℂ} (h : u 2 = g * u 3) :
    (star u ⬝ᵥ (twisted g₀ g₁ g *ᵥ u)).re =
      g₀ * normSq (u 0) + g₁ * normSq (u 1) + 2 * normSq g * normSq (u 3) := by
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four, twisted, h, Complex.normSq_apply]
  ring

/-- `twisted (-g₀) (-g₁) (-g) = -(twisted g₀ g₁ g)`. -/
theorem twisted_neg (g₀ g₁ : ℝ) (g : ℂ) : twisted (-g₀) (-g₁) (-g) = -twisted g₀ g₁ g := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [twisted, Matrix.neg_apply]

theorem selfAdjoint_twisted_neg {g₀ g₁ : ℝ} {g : ℂ} {E : Matrix (Fin 4) (Fin 4) ℂ}
    (h : IsSelfAdjointFor (twisted g₀ g₁ g) E) :
    IsSelfAdjointFor (twisted (-g₀) (-g₁) (-g)) E := by
  have h' : Eᴴ * twisted g₀ g₁ g = twisted g₀ g₁ g * E := h
  show Eᴴ * twisted (-g₀) (-g₁) (-g) = twisted (-g₀) (-g₁) (-g) * E
  rw [twisted_neg, Matrix.mul_neg, Matrix.neg_mul, h']

/-- No self-adjoint square root of `-1` when both real places are positive. -/
theorem no_timelike_pos {g₀ g₁ : ℝ} {g : ℂ} (h₀ : 0 < g₀) (h₁ : 0 < g₁)
    {E : Matrix (Fin 4) (Fin 4) ℂ} (hsa : IsSelfAdjointFor (twisted g₀ g₁ g) E)
    (hsq : E * E = -1) : False := by
  have key : ∀ x : Fin 4 → ℂ, x 2 = 0 → x 3 = 0 →
      (E 2 0 - g * E 3 0) * x 0 + (E 2 1 - g * E 3 1) * x 1 = 0 →
      g₀ * normSq (x 0) + g₁ * normSq (x 1) ≤ 0 := by
    intro x hx2 hx3 hab
    have hx : x 2 = g * x 3 := by rw [hx2, hx3, mul_zero]
    have hu : (E *ᵥ x) 2 = g * (E *ᵥ x) 3 := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hx2, hx3, mul_zero, add_zero]
      linear_combination hab
    have hxr := form_re (g₀ := g₀) (g₁ := g₁) hx
    have hur := form_re (g₀ := g₀) (g₁ := g₁) hu
    have h2 := congrArg Complex.re (form_neg_of_timelike hsa hsq x)
    rw [Complex.neg_re, hur, hxr, hx3, Complex.normSq_zero, mul_zero, add_zero] at h2
    have n0 := mul_nonneg h₀.le (Complex.normSq_nonneg ((E *ᵥ x) 0))
    have n1 := mul_nonneg h₁.le (Complex.normSq_nonneg ((E *ᵥ x) 1))
    have n3 := mul_nonneg (mul_nonneg (zero_le_two (α := ℝ)) (Complex.normSq_nonneg g))
      (Complex.normSq_nonneg ((E *ᵥ x) 3))
    linarith
  by_cases hp : E 2 0 - g * E 3 0 = 0
  · have h := key ![1, 0, 0, 0] rfl rfl (by
      show (E 2 0 - g * E 3 0) * 1 + (E 2 1 - g * E 3 1) * 0 = 0
      rw [hp]; ring)
    have h' : g₀ * normSq (1 : ℂ) + g₁ * normSq (0 : ℂ) ≤ 0 := h
    rw [Complex.normSq_one, Complex.normSq_zero] at h'
    linarith
  · have h := key ![E 2 1 - g * E 3 1, -(E 2 0 - g * E 3 0), 0, 0] rfl rfl (by
      show (E 2 0 - g * E 3 0) * (E 2 1 - g * E 3 1) +
        (E 2 1 - g * E 3 1) * (-(E 2 0 - g * E 3 0)) = 0
      ring)
    have h' : g₀ * normSq (E 2 1 - g * E 3 1) + g₁ * normSq (-(E 2 0 - g * E 3 0)) ≤ 0 := h
    have hp' : 0 < normSq (-(E 2 0 - g * E 3 0)) := Complex.normSq_pos.mpr (neg_ne_zero.mpr hp)
    have n0 := mul_nonneg h₀.le (Complex.normSq_nonneg (E 2 1 - g * E 3 1))
    have n1 := mul_pos h₁ hp'
    linarith

end

end TwistedClifford
