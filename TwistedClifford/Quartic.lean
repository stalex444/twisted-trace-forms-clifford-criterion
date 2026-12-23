module

public import TwistedClifford.Torus

@[expose] public section

/-!
# The two real roots of `x⁴ - x - 1` have opposite signs
-/

namespace TwistedClifford

/-- The two real roots of `x⁴ - x - 1` have opposite signs. -/
theorem quartic_roots_mul_neg {r₀ r₁ : ℝ} (h₀ : r₀ ^ 4 = r₀ + 1) (h₁ : r₁ ^ 4 = r₁ + 1)
    (hne : r₀ ≠ r₁) : r₀ * r₁ < 0 := by
  have hS : (r₀ + r₁) * (r₀ ^ 2 + r₁ ^ 2) = 1 := by
    have hsub : r₀ - r₁ ≠ 0 := sub_ne_zero.mpr hne
    have hfac : (r₀ - r₁) * ((r₀ + r₁) * (r₀ ^ 2 + r₁ ^ 2) - 1) = 0 := by
      linear_combination h₀ - h₁
    rcases mul_eq_zero.mp hfac with h | h
    · exact absurd h hsub
    · exact sub_eq_zero.mp h
  have gt1 : ∀ r : ℝ, r ^ 4 = r + 1 → 0 ≤ r → 1 < r := by
    intro r hr h0
    by_contra hh
    have hle : r ≤ 1 := not_lt.mp hh
    have h4 : r ^ 4 ≤ 1 := pow_le_one₀ h0 hle
    have hz : r = 0 := by linarith
    rw [hz] at hr
    norm_num at hr
  by_contra hcon
  have hprod : 0 ≤ r₀ * r₁ := not_lt.mp hcon
  have hQ : 0 ≤ r₀ ^ 2 + r₁ ^ 2 := by positivity
  have hsum : 0 < r₀ + r₁ := by
    by_contra hh
    have h := mul_nonneg (neg_nonneg.mpr (not_lt.mp hh)) hQ
    rw [neg_mul, hS] at h
    linarith
  have hr0 : 0 ≤ r₀ := by
    by_contra hh
    have hneg : r₀ < 0 := not_le.mp hh
    have hpos : 0 < r₁ := by linarith
    have h := mul_pos (neg_pos.mpr hneg) hpos
    rw [neg_mul] at h
    linarith
  have hr1 : 0 ≤ r₁ := by
    by_contra hh
    have hneg : r₁ < 0 := not_le.mp hh
    have hpos : 0 < r₀ := by linarith
    have h := mul_pos hpos (neg_pos.mpr hneg)
    rw [mul_neg] at h
    linarith
  have a0 := gt1 r₀ h₀ hr0
  have a1 := gt1 r₁ h₁ hr1
  have hA : 2 < r₀ + r₁ := by linarith
  have hB : 2 < r₀ ^ 2 + r₁ ^ 2 := by nlinarith [sq_nonneg (r₀ - 1), sq_nonneg (r₁ - 1)]
  have h := mul_pos (sub_pos.mpr hA) (sub_pos.mpr hB)
  have e : (r₀ + r₁ - 2) * (r₀ ^ 2 + r₁ ^ 2 - 2) =
      (r₀ + r₁) * (r₀ ^ 2 + r₁ ^ 2) - 2 * (r₀ + r₁) - 2 * (r₀ ^ 2 + r₁ ^ 2) + 4 := by ring
  rw [e, hS] at h
  linarith

end TwistedClifford
