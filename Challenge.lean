module

public import Mathlib

@[expose] public section

/-!
# Clifford sets for the twisted trace forms on `ℂ⁴`

A quartic number field with two real places and one complex place embeds into `ℂ⁴` by
`a ↦ (σ₁ a, σ₂ a, σ₃ a, conj (σ₃ a))`, and in these coordinates multiplication by a field element
is a diagonal matrix. No number field appears in the statements below: they are about `4 × 4`
complex matrices and the roots of `x⁴ = x + 1`.

* `D x`, for `x = (x₁, x₂, z)` in `ℝ × ℝ × ℂ`, is the diagonal matrix with entries
  `x₁, x₂, z, conj z`.
* `twisted g₀ g₁ g`, for real `g₀, g₁` and complex `g`, is the Hermitian matrix
  `diag(g₀, g₁) ⊕ [[0, g], [conj g, 0]]`. `IsTwisted G` says that `G` vanishes off the entries
  `(0,0), (1,1), (2,3), (3,2)`.
* `IsSelfAdjointFor G E` is `Eᴴ * G = G * E`: the matrix `E` is self-adjoint for the sesquilinear
  form `(u, v) ↦ u* G v` with Gram matrix `G`.
* `IsCliffordFor G E` says that `E` is a Clifford set for `G`: four matrices `E 0, E 1, E 2, E 3`,
  each self-adjoint for `G`, pairwise anticommuting, with squares `+1, +1, +1, -1` (`eta i` is the
  sign of the square of `E i`).

This file compares exactly these eleven statements.

1. `torus_comm_iff`: a matrix `G` satisfies `(D x)ᴴ * G = G * D x` for every `x` exactly when
   `IsTwisted G`. No hypothesis; `G` need not be Hermitian.
2. `isTwisted_iff_exists_twisted`: for Hermitian `G` (hypothesis `Gᴴ = G`), `IsTwisted G` holds
   exactly when `G = twisted g₀ g₁ g` for some real `g₀, g₁` and complex `g`.
3. `exists_timelike_iff`: a matrix `E`, self-adjoint for `twisted g₀ g₁ g`, with `E * E = -1`
   exists exactly when `g₀ * g₁ < 0`. Hypothesis: `g₀ ≠ 0` or `g₁ ≠ 0`; `g` is arbitrary and may
   be `0`.
4. `exists_clifford_iff`: `twisted g₀ g₁ g` has a Clifford set exactly when `g₀ * g₁ < 0`.
   Hypothesis: `g ≠ 0` only.
5. `clifford_eq_zero_of_det_eq_zero`: a matrix `G` with a Clifford set and `det G = 0` is `0`.
   Hypotheses: the Clifford set and the vanishing determinant; `G` need not be Hermitian.
6. `commutant_scalar`: a matrix `X` commuting with four pairwise anticommuting `4 × 4` complex
   matrices with squares `+1, +1, +1, -1` is a scalar matrix. Hypotheses: the squares, the
   anticommutation and the four commutations; no form is involved.
7. `form_unique`: if `E` is a Clifford set for `G` and each `E i` is self-adjoint for `G'`, then
   `G' = c G` for a real `c`. Hypotheses: `G` and `G'` Hermitian, `G ≠ 0`.
8. `torus_clifford_iff`: `G` satisfies `(D x)ᴴ * G = G * D x` for every `x` and has a Clifford set
   exactly when `G = twisted g₀ g₁ g` with `g ≠ 0` and `g₀ * g₁ < 0`. Hypotheses: `G` Hermitian,
   `G ≠ 0`.
9. `quartic_tick_clifford`: `twisted r₀ r₁ z` has a Clifford set. Hypotheses: `r₀ ≠ r₁` are real
   roots of `x⁴ = x + 1` and `z` is a complex root of it; `z` is not assumed non-real.
10. `not_clifford_untwisted`: `twisted 1 1 1` has no Clifford set. No hypothesis.
11. `exists_quartic_roots`: non-vacuity for statement 9; `x⁴ = x + 1` has two distinct real roots
    and a complex root with nonzero imaginary part.

Sources. The entry is source-based: several statements are known results, proved here
independently, in coordinates and without the Clifford algebra library of Mathlib.

* Statement 6 is Pauli's lemma on the Dirac matrices (W. Pauli, Ann. Inst. H. Poincaré 6 (1936),
  109–136, Lemme 7), stated there for four anticommuting matrices with squares `+1`; replacing
  `E 3` by `Complex.I • E 3` passes between the two conventions.
* Statement 7 is the uniqueness half of Proposition 7 of F. Besnard and N. Bizi, J. Geom. Phys.
  123 (2018), 292–309, in dimension 4 and signature `(3, 1)`; with squares `+1, -1, -1, -1` and a
  positivity condition, the uniqueness, up to a positive factor, is in the proof of Theorem 3.5
  of K. Sanders, Rev. Math. Phys. 22 (2010), 381–430 (the Dirac adjoint).
* For `g₀, g₁, g` nonzero the "only if" halves of statements 3 and 4 are the argument of Lemma 3
  of Besnard and Bizi (a self-adjoint `E` with `E * E = -1` reverses the sign of the form); the
  degenerate cases are proved here. Their Propositions 7 and 8, with Sylvester's law of inertia,
  give the criterion behind statement 4: a nondegenerate Hermitian form on `ℂ⁴` has a Clifford
  set exactly when its signature is `(2, 2)`.
* Statements 1 and 2 are the case `E = ℂ⁴`, with fixed algebra `ℝ × ℝ × ℂ`, of the description
  of the Hermitian forms compatible with an étale algebra with involution as the scaled trace
  forms (E. Bayer-Fluckiger, T.-Y. Lee and R. Parimala, J. Eur. Math. Soc. 20 (2018), 137–163,
  Proposition 1.4.1 and its proof, after G. Prasad and A. S. Rapinchuk, Comment. Math. Helv. 85
  (2010), 583–645, Proposition 7.1). The signature of `twisted g₀ g₁ g`, for `g₀, g₁, g` nonzero, is
  `(1 + p, 1 + n)` with `p` and `n` the numbers of positive and negative entries among `g₀, g₁`
  (Proposition 3.4.2 of Bayer-Fluckiger, Lee and Parimala, and its proof).
* Statement 5 is the irreducibility of a Clifford set on `ℂ⁴` applied to the kernel of `G`.
* Statements 4 and 8, which put the criterion in terms of the two real entries of a twisted trace
  form, and the instances 9 and 10, were not found stated in the literature searched; they
  combine the signature law with the `(2, 2)` criterion above.

No physical claim is compared.
-/

-- BEGIN DEFINITIONS (byte-identical in Challenge.lean and TwistedClifford/Defs.lean)

namespace TwistedClifford

open Matrix Complex

noncomputable section

/-- The coordinates of `x = (x₁, x₂, z)` in `ℝ × ℝ × ℂ`: `(x₁, x₂, z, conj z)`. The complex place
contributes its conjugate as the fourth coordinate. -/
def dvec (x : ℝ × ℝ × ℂ) : Fin 4 → ℂ := ![(x.1 : ℂ), (x.2.1 : ℂ), x.2.2, star x.2.2]

/-- Multiplication by `x` in embedding coordinates: the diagonal matrix with entries
`x₁, x₂, z, conj z`. The invertible `x` form the multiplication torus of a quartic field with two
real places and one complex place. -/
def D (x : ℝ × ℝ × ℂ) : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal (dvec x)

/-- The twisted-trace-form support pattern: `G` vanishes off `(0,0), (1,1), (2,3), (3,2)`. -/
def IsTwisted (G : Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  G 0 1 = 0 ∧ G 0 2 = 0 ∧ G 0 3 = 0 ∧ G 1 0 = 0 ∧ G 1 2 = 0 ∧ G 1 3 = 0 ∧
  G 2 0 = 0 ∧ G 2 1 = 0 ∧ G 2 2 = 0 ∧ G 3 0 = 0 ∧ G 3 1 = 0 ∧ G 3 3 = 0

/-- The twisted trace form `diag(g₀, g₁) ⊕ [[0, g], [star g, 0]]`. -/
def twisted (g₀ g₁ : ℝ) (g : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![(g₀ : ℂ), 0, 0, 0; 0, (g₁ : ℂ), 0, 0; 0, 0, 0, g; 0, 0, star g, 0]

/-- `E` is self-adjoint for the sesquilinear form with Gram matrix `G`. -/
def IsSelfAdjointFor (G E : Matrix (Fin 4) (Fin 4) ℂ) : Prop := Eᴴ * G = G * E

/-- The signs of the squares: `+1, +1, +1, -1`. -/
def eta (i : Fin 4) : ℂ := if i = 3 then -1 else 1

/-- Four `G`-self-adjoint, pairwise anticommuting matrices with squares `eta i`. -/
def IsCliffordFor (G : Matrix (Fin 4) (Fin 4) ℂ) (E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  (∀ i, IsSelfAdjointFor G (E i)) ∧ (∀ i, E i * E i = eta i • (1 : Matrix (Fin 4) (Fin 4) ℂ)) ∧
    ∀ i j, i ≠ j → E i * E j + E j * E i = 0

end

end TwistedClifford

-- END DEFINITIONS

namespace TwistedClifford

open Matrix

/-- **The torus commutant.** `(D x)ᴴ * G = G * D x` holds for every `x : ℝ × ℝ × ℂ` exactly when
`G` vanishes off the entries `(0,0), (1,1), (2,3), (3,2)`. No Hermitian hypothesis is made. -/
theorem torus_comm_iff (G : Matrix (Fin 4) (Fin 4) ℂ) :
    (∀ x, (D x)ᴴ * G = G * D x) ↔ IsTwisted G := by
  sorry

/-- **The Hermitian forms of the commutant.** For Hermitian `G`, the support pattern `IsTwisted G`
holds exactly when `G = twisted g₀ g₁ g` for some real `g₀, g₁` and complex `g`. -/
theorem isTwisted_iff_exists_twisted {G : Matrix (Fin 4) (Fin 4) ℂ} (hG : Gᴴ = G) :
    IsTwisted G ↔ ∃ g₀ g₁ : ℝ, ∃ g : ℂ, G = twisted g₀ g₁ g := by
  sorry

/-- **A self-adjoint square root of `-1`.** If `g₀` or `g₁` is nonzero, a matrix `E` that is
self-adjoint for `twisted g₀ g₁ g` and has `E * E = -1` exists exactly when `g₀ * g₁ < 0`. -/
theorem exists_timelike_iff (g₀ g₁ : ℝ) (g : ℂ) (h : g₀ ≠ 0 ∨ g₁ ≠ 0) :
    (∃ E, IsSelfAdjointFor (twisted g₀ g₁ g) E ∧ E * E = -1) ↔ g₀ * g₁ < 0 := by
  sorry

/-- **Existence of a Clifford set.** If `g ≠ 0`, the form `twisted g₀ g₁ g` has a Clifford set
exactly when `g₀ * g₁ < 0`. -/
theorem exists_clifford_iff (g₀ g₁ : ℝ) (g : ℂ) (hg : g ≠ 0) :
    (∃ E, IsCliffordFor (twisted g₀ g₁ g) E) ↔ g₀ * g₁ < 0 := by
  sorry

/-- **Zero or nondegenerate.** A matrix `G` that has a Clifford set and determinant `0` is the
zero matrix. No Hermitian hypothesis is made. -/
theorem clifford_eq_zero_of_det_eq_zero {G : Matrix (Fin 4) (Fin 4) ℂ}
    {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFor G E) (hdet : G.det = 0) :
    G = 0 := by
  sorry

/-- **The commutant is scalar.** A matrix commuting with four pairwise anticommuting `4 × 4`
complex matrices whose squares are `+1, +1, +1, -1` is a scalar matrix. -/
theorem commutant_scalar {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    (hsq : ∀ i, E i * E i = eta i • (1 : Matrix (Fin 4) (Fin 4) ℂ))
    (hac : ∀ i j, i ≠ j → E i * E j + E j * E i = 0)
    {X : Matrix (Fin 4) (Fin 4) ℂ} (hX : ∀ i, X * E i = E i * X) : ∃ c : ℂ, X = c • 1 := by
  sorry

/-- **Uniqueness of the form.** If `E` is a Clifford set for a nonzero Hermitian `G`, every
Hermitian `G'` for which each `E i` is self-adjoint is a real multiple of `G`. -/
theorem form_unique {G G' : Matrix (Fin 4) (Fin 4) ℂ}
    {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    (hG : Gᴴ = G) (hG' : G'ᴴ = G') (hne : G ≠ 0) (h : IsCliffordFor G E)
    (h' : ∀ i, IsSelfAdjointFor G' (E i)) : ∃ c : ℝ, G' = (c : ℂ) • G := by
  sorry

/-- **The joined statement.** A nonzero Hermitian `G` satisfies `(D x)ᴴ * G = G * D x` for every
`x` and has a Clifford set exactly when `G = twisted g₀ g₁ g` with `g ≠ 0` and `g₀ * g₁ < 0`. -/
theorem torus_clifford_iff {G : Matrix (Fin 4) (Fin 4) ℂ} (hG : Gᴴ = G)
    (hne : G ≠ 0) :
    ((∀ x, (D x)ᴴ * G = G * D x) ∧ ∃ E, IsCliffordFor G E) ↔
      ∃ g₀ g₁ : ℝ, ∃ g : ℂ, G = twisted g₀ g₁ g ∧ g ≠ 0 ∧ g₀ * g₁ < 0 := by
  sorry

/-- **The quartic `x⁴ = x + 1`.** For two distinct real roots `r₀, r₁` and any complex root `z`,
the form `twisted r₀ r₁ z` has a Clifford set. -/
theorem quartic_tick_clifford {r₀ r₁ : ℝ} (h₀ : r₀ ^ 4 = r₀ + 1) (h₁ : r₁ ^ 4 = r₁ + 1)
    (hne : r₀ ≠ r₁) {z : ℂ} (hz : z ^ 4 = z + 1) : ∃ E, IsCliffordFor (twisted r₀ r₁ z) E := by
  sorry

/-- **Equal signs at the real places.** The form `twisted 1 1 1` has no Clifford set. -/
theorem not_clifford_untwisted : ¬ ∃ E, IsCliffordFor (twisted 1 1 1) E := by
  sorry

/-- Non-vacuity of `quartic_tick_clifford`: `x⁴ = x + 1` has two distinct real roots and a
non-real complex root. -/
theorem exists_quartic_roots :
    ∃ r₀ r₁ : ℝ, ∃ z : ℂ,
      r₀ ^ 4 = r₀ + 1 ∧ r₁ ^ 4 = r₁ + 1 ∧ r₀ ≠ r₁ ∧ z ^ 4 = z + 1 ∧ z.im ≠ 0 := by
  sorry

end TwistedClifford
