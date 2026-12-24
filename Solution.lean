module

public import Mathlib
public import TwistedClifford.Controls

@[expose] public section

/-!
# Proofs of the compared statements

The statements are those of `Challenge.lean`, word for word; the definitions are those of
`TwistedClifford/Defs.lean`, which `Challenge.lean` carries byte-identically. The proofs:
`TwistedClifford.Torus` (statements 1 and 2), `TwistedClifford.Existence`,
`TwistedClifford.NonExistence`, `TwistedClifford.Quartic` and `TwistedClifford.Main` (statements
3, 4 and 8 with every hypothesis, statement 9 for an arbitrary nonzero complex entry, and
statement 10), `TwistedClifford.Unique` (the scalar commutant and the uniqueness of the form) and
`TwistedClifford.Controls` (statement 5, the forms with the weakened hypotheses compared here,
and the roots of the quartic).
-/

namespace TwistedClifford

open Matrix

/-- **The torus commutant.** `(D x)ᴴ * G = G * D x` holds for every `x : ℝ × ℝ × ℂ` exactly when
`G` vanishes off the entries `(0,0), (1,1), (2,3), (3,2)`. No Hermitian hypothesis is made. -/
theorem torus_comm_iff (G : Matrix (Fin 4) (Fin 4) ℂ) :
    (∀ x, (D x)ᴴ * G = G * D x) ↔ IsTwisted G :=
  torus_comm_iff_aux G

/-- **The Hermitian forms of the commutant.** For Hermitian `G`, the support pattern `IsTwisted G`
holds exactly when `G = twisted g₀ g₁ g` for some real `g₀, g₁` and complex `g`. -/
theorem isTwisted_iff_exists_twisted {G : Matrix (Fin 4) (Fin 4) ℂ} (hG : Gᴴ = G) :
    IsTwisted G ↔ ∃ g₀ g₁ : ℝ, ∃ g : ℂ, G = twisted g₀ g₁ g :=
  isTwisted_iff_exists_twisted_aux hG

/-- **A self-adjoint square root of `-1`.** If `g₀` or `g₁` is nonzero, a matrix `E` that is
self-adjoint for `twisted g₀ g₁ g` and has `E * E = -1` exists exactly when `g₀ * g₁ < 0`. -/
theorem exists_timelike_iff (g₀ g₁ : ℝ) (g : ℂ) (h : g₀ ≠ 0 ∨ g₁ ≠ 0) :
    (∃ E, IsSelfAdjointFor (twisted g₀ g₁ g) E ∧ E * E = -1) ↔ g₀ * g₁ < 0 :=
  exists_timelike_iff_of_or g₀ g₁ g h

/-- **Existence of a Clifford set.** If `g ≠ 0`, the form `twisted g₀ g₁ g` has a Clifford set
exactly when `g₀ * g₁ < 0`. -/
theorem exists_clifford_iff (g₀ g₁ : ℝ) (g : ℂ) (hg : g ≠ 0) :
    (∃ E, IsCliffordFor (twisted g₀ g₁ g) E) ↔ g₀ * g₁ < 0 :=
  exists_clifford_iff_of_g g₀ g₁ g hg

/-- **Zero or nondegenerate.** A matrix `G` that has a Clifford set and determinant `0` is the
zero matrix. No Hermitian hypothesis is made. -/
theorem clifford_eq_zero_of_det_eq_zero {G : Matrix (Fin 4) (Fin 4) ℂ}
    {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFor G E) (hdet : G.det = 0) :
    G = 0 :=
  clifford_eq_zero_of_det_eq_zero_aux h hdet

/-- **The commutant is scalar.** A matrix commuting with four pairwise anticommuting `4 × 4`
complex matrices whose squares are `+1, +1, +1, -1` is a scalar matrix. -/
theorem commutant_scalar {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    (hsq : ∀ i, E i * E i = eta i • (1 : Matrix (Fin 4) (Fin 4) ℂ))
    (hac : ∀ i j, i ≠ j → E i * E j + E j * E i = 0)
    {X : Matrix (Fin 4) (Fin 4) ℂ} (hX : ∀ i, X * E i = E i * X) : ∃ c : ℂ, X = c • 1 :=
  commutant_scalar_aux hsq hac hX

/-- **Uniqueness of the form.** If `E` is a Clifford set for a nonzero Hermitian `G`, every
Hermitian `G'` for which each `E i` is self-adjoint is a real multiple of `G`. -/
theorem form_unique {G G' : Matrix (Fin 4) (Fin 4) ℂ}
    {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    (hG : Gᴴ = G) (hG' : G'ᴴ = G') (hne : G ≠ 0) (h : IsCliffordFor G E)
    (h' : ∀ i, IsSelfAdjointFor G' (E i)) : ∃ c : ℝ, G' = (c : ℂ) • G :=
  form_unique_of_ne_zero hG hG' hne h h'

/-- **The joined statement.** A nonzero Hermitian `G` satisfies `(D x)ᴴ * G = G * D x` for every
`x` and has a Clifford set exactly when `G = twisted g₀ g₁ g` with `g ≠ 0` and `g₀ * g₁ < 0`. -/
theorem torus_clifford_iff {G : Matrix (Fin 4) (Fin 4) ℂ} (hG : Gᴴ = G)
    (hne : G ≠ 0) :
    ((∀ x, (D x)ᴴ * G = G * D x) ∧ ∃ E, IsCliffordFor G E) ↔
      ∃ g₀ g₁ : ℝ, ∃ g : ℂ, G = twisted g₀ g₁ g ∧ g ≠ 0 ∧ g₀ * g₁ < 0 :=
  torus_clifford_iff_of_ne_zero hG hne

/-- **The quartic `x⁴ = x + 1`.** For two distinct real roots `r₀, r₁` and any complex root `z`,
the form `twisted r₀ r₁ z` has a Clifford set. -/
theorem quartic_tick_clifford {r₀ r₁ : ℝ} (h₀ : r₀ ^ 4 = r₀ + 1) (h₁ : r₁ ^ 4 = r₁ + 1)
    (hne : r₀ ≠ r₁) {z : ℂ} (hz : z ^ 4 = z + 1) : ∃ E, IsCliffordFor (twisted r₀ r₁ z) E :=
  quartic_tick_clifford_at_root h₀ h₁ hne hz

/-- **Equal signs at the real places.** The form `twisted 1 1 1` has no Clifford set. -/
theorem not_clifford_untwisted : ¬ ∃ E, IsCliffordFor (twisted 1 1 1) E :=
  not_clifford_untwisted_aux

/-- Non-vacuity of `quartic_tick_clifford`: `x⁴ = x + 1` has two distinct real roots and a
non-real complex root. -/
theorem exists_quartic_roots :
    ∃ r₀ r₁ : ℝ, ∃ z : ℂ,
      r₀ ^ 4 = r₀ + 1 ∧ r₁ ^ 4 = r₁ + 1 ∧ r₀ ≠ r₁ ∧ z ^ 4 = z + 1 ∧ z.im ≠ 0 :=
  exists_quartic_roots_aux

end TwistedClifford
