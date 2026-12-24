module

public import Mathlib
public import TwistedClifford.Controls
public import TwistedClifford.TorusLorentz

@[expose] public section

namespace TwistedClifford

open Matrix Complex

/-!
# The Clifford map of the trace form (statement 30)

The trace form of the algebra `ℝ × ℝ × ℂ` is `x ↦ x₁² + x₂² + 2 re (z²)`. In the real coordinates
`(x₁, x₂, re z, im z)` it is `diag(1, 1, 2, -2)`.

* `extB_map_of_clifford`: for a Clifford set `E` of `G`, the map
  `γ x = x₁ • E 0 + x₂ • E 1 + (√2 re z) • E 2 + (√2 im z) • E 3` is real-linear, its values are
  self-adjoint for `G`, and `γ x * γ x` is the trace form of `x` times the identity.
* `extB_clifford_of_map`: conversely, by polarization (`extB_polar`) the images of `(1, 0, 0)`,
  `(0, 1, 0)`, `(0, 0, 1)` and `(0, 0, I)` anticommute pairwise, and after the last two are
  divided by `√2` the four are a Clifford set.
* `exists_clifford_map_iff_aux`: with statement 4, such a map exists for `twisted g₀ g₁ g`,
  `g ≠ 0`, exactly when `g₀ * g₁ < 0`.

Helper lemmas carry the prefix `extB_`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ### Statement 30: the Clifford map -/

theorem extB_sa_rsmul {G A : Matrix (Fin 4) (Fin 4) ℂ} (r : ℝ) (hA : IsSelfAdjointFor G A) :
    IsSelfAdjointFor G (r • A) := by
  unfold IsSelfAdjointFor at hA ⊢
  rw [conjTranspose_smul, star_trivial, smul_mul_assoc, mul_smul_comm, hA]

/-- From a Clifford set to a Clifford map. -/
theorem extB_map_of_clifford {G : Matrix (Fin 4) (Fin 4) ℂ}
    {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (hE : IsCliffordFor G E) :
    ∃ γ : (ℝ × ℝ × ℂ) →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℂ,
      (∀ x, IsSelfAdjointFor G (γ x)) ∧
        ∀ x, γ x * γ x =
          ((x.1 ^ 2 + x.2.1 ^ 2 + 2 * (x.2.2 ^ 2).re : ℝ) : ℂ) •
            (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  obtain ⟨hsa, hsq, hac⟩ := hE
  have hfam : IsCliffordFamily E := ⟨hsq, hac⟩
  have hsa' : ∀ i, (E i)ᴴ * G = G * E i := hsa
  obtain ⟨γ, hγ⟩ : ∃ γ : (ℝ × ℝ × ℂ) →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℂ,
      ∀ x, γ x = x.1 • E 0 + x.2.1 • E 1 + x.2.2.re • (Real.sqrt 2 • E 2) +
        x.2.2.im • (Real.sqrt 2 • E 3) :=
    ⟨(LinearMap.fst ℝ ℝ (ℝ × ℂ)).smulRight (E 0) +
        ((LinearMap.fst ℝ ℝ ℂ).comp (LinearMap.snd ℝ ℝ (ℝ × ℂ))).smulRight (E 1) +
        (Complex.reLm.comp ((LinearMap.snd ℝ ℝ ℂ).comp (LinearMap.snd ℝ ℝ (ℝ × ℂ)))).smulRight
          (Real.sqrt 2 • E 2) +
        (Complex.imLm.comp ((LinearMap.snd ℝ ℝ ℂ).comp (LinearMap.snd ℝ ℝ (ℝ × ℂ)))).smulRight
          (Real.sqrt 2 • E 3),
      fun x => rfl⟩
  refine ⟨γ, fun x => ?_, fun x => ?_⟩
  · rw [hγ]
    unfold IsSelfAdjointFor
    simp only [conjTranspose_add, conjTranspose_smul, star_trivial, add_mul, mul_add,
      smul_mul_assoc, mul_smul_comm, hsa']
  · have hc : γ x = (x.1 : ℂ) • E 0 + (x.2.1 : ℂ) • E 1 +
        ((x.2.2.re * Real.sqrt 2 : ℝ) : ℂ) • E 2 + ((x.2.2.im * Real.sqrt 2 : ℝ) : ℂ) • E 3 := by
      rw [hγ]
      simp only [smul_smul]
      simp only [extB_rsmul]
    have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hre2 : (x.2.2 ^ 2).re = x.2.2.re * x.2.2.re - x.2.2.im * x.2.2.im := by
      rw [pow_two, Complex.mul_re]
    have key : x.1 ^ 2 + x.2.1 ^ 2 + (x.2.2.re * Real.sqrt 2) ^ 2 -
        (x.2.2.im * Real.sqrt 2) ^ 2 = x.1 ^ 2 + x.2.1 ^ 2 + 2 * (x.2.2 ^ 2).re := by
      rw [hre2]
      linear_combination (x.2.2.re ^ 2 - x.2.2.im ^ 2) * hs
    rw [hc, extB_vec_sq hfam]
    congr 1
    exact_mod_cast key

theorem extB_clifford_of_four {G F0 F1 F2 F3 : Matrix (Fin 4) (Fin 4) ℂ}
    (sa0 : IsSelfAdjointFor G F0) (sa1 : IsSelfAdjointFor G F1) (sa2 : IsSelfAdjointFor G F2)
    (sa3 : IsSelfAdjointFor G F3) (s0 : F0 * F0 = 1) (s1 : F1 * F1 = 1) (s2 : F2 * F2 = 1)
    (s3 : F3 * F3 = -1) (a01 : F0 * F1 + F1 * F0 = 0) (a02 : F0 * F2 + F2 * F0 = 0)
    (a03 : F0 * F3 + F3 * F0 = 0) (a12 : F1 * F2 + F2 * F1 = 0) (a13 : F1 * F3 + F3 * F1 = 0)
    (a23 : F2 * F3 + F3 * F2 = 0) : IsCliffordFor G ![F0, F1, F2, F3] := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact sa0
    · exact sa1
    · exact sa2
    · exact sa3
  · intro i
    fin_cases i
    · show F0 * F0 = eta 0 • (1 : Matrix (Fin 4) (Fin 4) ℂ)
      rw [s0, eta_zero, one_smul]
    · show F1 * F1 = eta 1 • (1 : Matrix (Fin 4) (Fin 4) ℂ)
      rw [s1, eta_one, one_smul]
    · show F2 * F2 = eta 2 • (1 : Matrix (Fin 4) (Fin 4) ℂ)
      rw [s2, eta_two, one_smul]
    · show F3 * F3 = eta 3 • (1 : Matrix (Fin 4) (Fin 4) ℂ)
      rw [s3, eta_three, neg_smul, one_smul]
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact a01
    · exact a02
    · exact a03
    · exact (add_comm _ _).trans a01
    · exact absurd rfl hij
    · exact a12
    · exact a13
    · exact (add_comm _ _).trans a02
    · exact (add_comm _ _).trans a12
    · exact absurd rfl hij
    · exact a23
    · exact (add_comm _ _).trans a03
    · exact (add_comm _ _).trans a13
    · exact (add_comm _ _).trans a23
    · exact absurd rfl hij

/-- Polarization: two vectors with additive squares give anticommuting images. -/
theorem extB_polar {γ : (ℝ × ℝ × ℂ) →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℂ}
    (hq : ∀ x, γ x * γ x =
      ((x.1 ^ 2 + x.2.1 ^ 2 + 2 * (x.2.2 ^ 2).re : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ))
    (x y : ℝ × ℝ × ℂ)
    (hxy : (x + y).1 ^ 2 + (x + y).2.1 ^ 2 + 2 * ((x + y).2.2 ^ 2).re =
      (x.1 ^ 2 + x.2.1 ^ 2 + 2 * (x.2.2 ^ 2).re) + (y.1 ^ 2 + y.2.1 ^ 2 + 2 * (y.2.2 ^ 2).re)) :
    γ x * γ y + γ y * γ x = 0 := by
  have h3 : γ x * γ y + γ y * γ x = γ (x + y) * γ (x + y) - γ x * γ x - γ y * γ y := by
    rw [map_add, add_mul, mul_add, mul_add]
    abel
  rw [h3, hq (x + y), hq x, hq y, hxy]
  push_cast
  module

/-- From a Clifford map to a Clifford set. -/
theorem extB_clifford_of_map {G : Matrix (Fin 4) (Fin 4) ℂ}
    (γ : (ℝ × ℝ × ℂ) →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℂ)
    (hsa : ∀ x, IsSelfAdjointFor G (γ x))
    (hq : ∀ x, γ x * γ x =
      ((x.1 ^ 2 + x.2.1 ^ 2 + 2 * (x.2.2 ^ 2).re : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) :
    ∃ E, IsCliffordFor G E := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t * t = 1 / 2 :=
    ⟨Real.sqrt (1 / 2), Real.mul_self_sqrt (by norm_num)⟩
  have p01 := extB_polar hq (1, 0, 0) (0, 1, 0) (by norm_num [pow_two])
  have p02 := extB_polar hq (1, 0, 0) (0, 0, 1) (by norm_num [pow_two])
  have p03 := extB_polar hq (1, 0, 0) (0, 0, I) (by norm_num [pow_two])
  have p12 := extB_polar hq (0, 1, 0) (0, 0, 1) (by norm_num [pow_two])
  have p13 := extB_polar hq (0, 1, 0) (0, 0, I) (by norm_num [pow_two])
  have p23 := extB_polar hq (0, 0, 1) (0, 0, I) (by norm_num [pow_two])
  have q0 : γ (1, 0, 0) * γ (1, 0, 0) = 1 := by
    rw [hq]
    norm_num
  have q1 : γ (0, 1, 0) * γ (0, 1, 0) = 1 := by
    rw [hq]
    norm_num
  have q2 : (t • γ (0, 0, 1)) * (t • γ (0, 0, 1)) = 1 := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, hq, ht, extB_rsmul, smul_smul]
    norm_num
  have q3 : (t • γ (0, 0, I)) * (t • γ (0, 0, I)) = -1 := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, hq, ht, extB_rsmul, smul_smul]
    norm_num
  have a02 : γ (1, 0, 0) * (t • γ (0, 0, 1)) + (t • γ (0, 0, 1)) * γ (1, 0, 0) = 0 := by
    simp only [mul_smul_comm, smul_mul_assoc, ← smul_add, p02, smul_zero]
  have a03 : γ (1, 0, 0) * (t • γ (0, 0, I)) + (t • γ (0, 0, I)) * γ (1, 0, 0) = 0 := by
    simp only [mul_smul_comm, smul_mul_assoc, ← smul_add, p03, smul_zero]
  have a12 : γ (0, 1, 0) * (t • γ (0, 0, 1)) + (t • γ (0, 0, 1)) * γ (0, 1, 0) = 0 := by
    simp only [mul_smul_comm, smul_mul_assoc, ← smul_add, p12, smul_zero]
  have a13 : γ (0, 1, 0) * (t • γ (0, 0, I)) + (t • γ (0, 0, I)) * γ (0, 1, 0) = 0 := by
    simp only [mul_smul_comm, smul_mul_assoc, ← smul_add, p13, smul_zero]
  have a23 : (t • γ (0, 0, 1)) * (t • γ (0, 0, I)) + (t • γ (0, 0, I)) * (t • γ (0, 0, 1)) =
      0 := by
    simp only [mul_smul_comm, smul_mul_assoc, ← smul_add, p23, smul_zero]
  exact ⟨_, extB_clifford_of_four (hsa (1, 0, 0)) (hsa (0, 1, 0))
    (extB_sa_rsmul t (hsa (0, 0, 1))) (extB_sa_rsmul t (hsa (0, 0, I))) q0 q1 q2 q3 p01 a02 a03
    a12 a13 a23⟩

/-- 30 -/
theorem exists_clifford_map_iff_aux (g₀ g₁ : ℝ) (g : ℂ) (hg : g ≠ 0) :
    (∃ γ : (ℝ × ℝ × ℂ) →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℂ,
      (∀ x, IsSelfAdjointFor (twisted g₀ g₁ g) (γ x)) ∧
        ∀ x, γ x * γ x =
          ((x.1 ^ 2 + x.2.1 ^ 2 + 2 * (x.2.2 ^ 2).re : ℝ) : ℂ) •
            (1 : Matrix (Fin 4) (Fin 4) ℂ)) ↔
      g₀ * g₁ < 0 := by
  constructor
  · rintro ⟨γ, hsa, hq⟩
    exact (exists_clifford_iff_of_g g₀ g₁ g hg).mp (extB_clifford_of_map γ hsa hq)
  · intro h
    obtain ⟨E, hE⟩ := (exists_clifford_iff_of_g g₀ g₁ g hg).mpr h
    exact extB_map_of_clifford hE

end TwistedClifford
