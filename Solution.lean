module

public import Mathlib
public import TwistedClifford.ControlsExt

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

For statements 12 to 31: `TwistedClifford.Basis` (12, 13, 14: the sixteen products are a basis,
their traces, Pauli's theorem), `TwistedClifford.UnitaryAlgebra` (15 and 16 with a Hermitian
hypothesis that is not used; 17 and 18: the action of the six products of two on the members),
`TwistedClifford.Conjugacy` (19: the ten are closed under the commutator; 21; 20 and 22 with
fuller hypotheses), `TwistedClifford.FormsMeet` (23, and 24 in the direction from the two
conditions), `TwistedClifford.TorusLorentz` (25, 26, 27, and the existence half of 28),
`TwistedClifford.CliffordMap` (30) and `TwistedClifford.ControlsExt` (the forms compared here of
15, 16, 20, 22, 24, 28, 29 and 31, with hypotheses deleted or conclusions sharpened, and the
controls). `TwistedClifford.Extension` imports the six proof files.
-/

namespace TwistedClifford

open Matrix Complex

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

/-- **The sixteen products are a basis.** For a Clifford family, every `4 × 4` complex matrix is
a combination of the sixteen ordered products `cprod E S` in exactly one way. -/
theorem cprod_basis {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E)
    (X : Matrix (Fin 4) (Fin 4) ℂ) :
    ∃! c : Finset (Fin 4) → ℂ, X = ∑ S, c S • cprod E S :=
  cprod_basis_aux h X

/-- **Traces.** For a Clifford family, every product `cprod E S` with `S` nonempty has trace `0`. -/
theorem trace_cprod {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E)
    {S : Finset (Fin 4)} (hS : S ≠ ∅) : (cprod E S).trace = 0 :=
  trace_cprod_aux h hS

/-- **Conjugacy of Clifford families.** Two Clifford families are conjugate by an invertible
matrix. -/
theorem pauli {E E' : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E)
    (h' : IsCliffordFamily E') :
    ∃ S : Matrix (Fin 4) (Fin 4) ℂ, S.det ≠ 0 ∧ ∀ i, E' i * S = S * E i :=
  pauli_aux h h'

/-- **The unitary Lie algebra.** Let `E` be a Clifford set for a nonzero `G`. A matrix is skew for
`G` exactly when it is a real combination of the six products of two members, the four products
of three, and `I` times the identity, the four members and the fourfold product. No Hermitian
hypothesis is made. -/
theorem skew_iff {G : Matrix (Fin 4) (Fin 4) ℂ} {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    (hne : G ≠ 0) (h : IsCliffordFor G E) (X : Matrix (Fin 4) (Fin 4) ℂ) :
    IsSkewFor G X ↔ ∃ c : Finset (Fin 4) → ℝ, X = ∑ S, ((c S : ℂ) * phase S) • cprod E S :=
  skew_iff_of_ne_zero hne h X

/-- **The fifteen.** In the setting of `skew_iff`, the matrices that are skew for `G` and have
trace `0` are the real combinations of the fifteen products other than the identity:
`6 + 4 + 4 + 1`. -/
theorem skew_trace_zero_iff {G : Matrix (Fin 4) (Fin 4) ℂ} {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    (hne : G ≠ 0) (h : IsCliffordFor G E) (X : Matrix (Fin 4) (Fin 4) ℂ) :
    (IsSkewFor G X ∧ X.trace = 0) ↔
      ∃ c : Finset (Fin 4) → ℝ, c ∅ = 0 ∧ X = ∑ S, ((c S : ℂ) * phase S) • cprod E S :=
  skew_trace_zero_iff_of_ne_zero hne h X

/-- **The action on the members.** For a Clifford family, the commutator with an element `B` of
`lorentz E` maps the real span of the members to itself, by one real matrix `A`, and `A` is skew
for `diag(1, 1, 1, -1)`. -/
theorem lorentz_action {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E)
    {B : Matrix (Fin 4) (Fin 4) ℂ} (hB : B ∈ lorentz E) :
    ∃! A : Matrix (Fin 4) (Fin 4) ℝ, Aᵀ * etaR + etaR * A = 0 ∧
      ∀ k, B * E k - E k * B = ∑ l, (A l k : ℂ) • E l :=
  lorentz_action_aux h hB

/-- **Every skew matrix occurs once.** For a Clifford family, each real matrix `A` that is skew
for `diag(1, 1, 1, -1)` is the action of exactly one element of `lorentz E`. -/
theorem lorentz_action_surjective {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E)
    {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : Aᵀ * etaR + etaR * A = 0) :
    ∃! B : Matrix (Fin 4) (Fin 4) ℂ, B ∈ lorentz E ∧
      ∀ k, B * E k - E k * B = ∑ l, (A l k : ℂ) • E l :=
  lorentz_action_surjective_aux h hA

/-- **The ten.** For a Clifford family, the real span of the six products of two members and the
four products of three is closed under the commutator. -/
theorem ten_bracket {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E)
    {X Y : Matrix (Fin 4) (Fin 4) ℂ} (hX : X ∈ ten E) (hY : Y ∈ ten E) :
    X * Y - Y * X ∈ ten E :=
  ten_bracket_aux h hX hY

/-- **Clifford sets of one form.** Two Clifford sets `E`, `E'` for the same `G` are conjugate, up
to one overall sign, by an invertible matrix preserving `G`. No hypothesis is made on `G`. -/
theorem clifford_conj_unitary {G : Matrix (Fin 4) (Fin 4) ℂ}
    {E E' : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFor G E)
    (h' : IsCliffordFor G E') :
    ∃ U : Matrix (Fin 4) (Fin 4) ℂ, U.det ≠ 0 ∧ IsUnitaryFor G U ∧
      ((∀ i, E' i * U = U * E i) ∨ (∀ i, E' i * U = -(U * E i))) :=
  clifford_conj_unitary_aux' h h'

/-- **The sign is not removable.** A Clifford set for a nonzero `G` is not conjugate to its
negative by a matrix preserving `G`. -/
theorem clifford_not_conj_neg {G : Matrix (Fin 4) (Fin 4) ℂ}
    {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (hne : G ≠ 0) (h : IsCliffordFor G E) :
    ¬ ∃ U : Matrix (Fin 4) (Fin 4) ℂ, IsUnitaryFor G U ∧ ∀ i, E i * U = -(U * E i) :=
  clifford_not_conj_neg_aux hne h

/-- **The stabilizer.** A matrix that preserves a nonzero `G` and commutes with the four members
of a Clifford family is a scalar of absolute value `1`. -/
theorem unitary_stabilizer {G : Matrix (Fin 4) (Fin 4) ℂ}
    {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (hne : G ≠ 0) (h : IsCliffordFamily E)
    {U : Matrix (Fin 4) (Fin 4) ℂ} (hU : IsUnitaryFor G U) (hc : ∀ i, E i * U = U * E i) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ U = c • 1 :=
  unitary_stabilizer_of_family hne h hU hc

/-- **Two twisted forms: the common skew operators.** The matrices skew for both
`twisted a₀ a₁ a` and `twisted b₀ b₁ b` are exactly the `I • D x` if and only if
`a₀ * b₁ ≠ a₁ * b₀` and `b * star a` is not real. No form is assumed nondegenerate. -/
theorem skew_inter_iff_sharp (a₀ a₁ b₀ b₁ : ℝ) (a b : ℂ) :
    (∀ X : Matrix (Fin 4) (Fin 4) ℂ,
      (IsSkewFor (twisted a₀ a₁ a) X ∧ IsSkewFor (twisted b₀ b₁ b) X) ↔
        ∃ x : ℝ × ℝ × ℂ, X = I • D x) ↔
      (a₀ * b₁ ≠ a₁ * b₀ ∧ (b * star a).im ≠ 0) :=
  skew_inter_iff_sharp_aux a₀ a₁ b₀ b₁ a b

/-- **Two twisted forms: the common self-adjoint operators.** The matrices self-adjoint for both
`twisted a₀ a₁ a` and `twisted b₀ b₁ b` are exactly the multiplications `D x` if and only if
`a₀ * b₁ ≠ a₁ * b₀` and `b * star a` is not real. -/
theorem selfAdjoint_inter_iff_sharp (a₀ a₁ b₀ b₁ : ℝ) (a b : ℂ) :
    (∀ X : Matrix (Fin 4) (Fin 4) ℂ,
      (IsSelfAdjointFor (twisted a₀ a₁ a) X ∧ IsSelfAdjointFor (twisted b₀ b₁ b) X) ↔
        ∃ x : ℝ × ℝ × ℂ, X = D x) ↔
      (a₀ * b₁ ≠ a₁ * b₀ ∧ (b * star a).im ≠ 0) :=
  selfAdjoint_inter_iff_sharp_aux a₀ a₁ b₀ b₁ a b

/-- **The torus against the six and the fourfold product.** For a Clifford family, if an element
`B` of `lorentz E` plus `δ` times `I • omega E` equals `I • D x`, then `x = (t, t, -t + v * I)`
with `v = 2 * δ` or `v = -(2 * δ)`, and `B * B = (δ ^ 2 - t ^ 2) • 1 + (2 * δ * t) • omega E`. No
form enters. -/
theorem torus_lorentz_dilation {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E)
    {B : Matrix (Fin 4) (Fin 4) ℂ} (hB : B ∈ lorentz E) {δ : ℝ} {x : ℝ × ℝ × ℂ}
    (hx : B + (δ : ℂ) • (I • omega E) = I • D x) :
    x.1 = x.2.1 ∧ x.2.2.re = -x.1 ∧ (x.2.2.im = 2 * δ ∨ x.2.2.im = -(2 * δ)) ∧
      B * B = ((δ ^ 2 - x.1 ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) +
        ((2 * δ * x.1 : ℝ) : ℂ) • omega E :=
  torus_lorentz_dilation_aux h hB hx

/-- **The torus against the six.** For a Clifford family, an `I • D x` that lies in `lorentz E`
has `x = (t, t, -t)` for a real `t`. -/
theorem torus_lorentz {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E)
    {x : ℝ × ℝ × ℂ} (hx : I • D x ∈ lorentz E) : ∃ t : ℝ, x = (t, t, -(t : ℂ)) :=
  torus_lorentz_aux h hx

/-- **The imaginary direction of the complex place.** For a Clifford family, if an element `B` of
`lorentz E` plus `δ` times `I • omega E` equals `I • D (0, 0, v * I)`, then `4 * δ ^ 2 = v ^ 2`
and `B * B = (v ^ 2 / 4) • 1`. -/
theorem time_generator {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E)
    {B : Matrix (Fin 4) (Fin 4) ℂ} (hB : B ∈ lorentz E) {δ v : ℝ}
    (hx : B + (δ : ℂ) • (I • omega E) = I • D (0, 0, (v : ℂ) * I)) :
    4 * δ ^ 2 = v ^ 2 ∧ B * B = ((v ^ 2 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) :=
  time_generator_aux h hB hx

/-- **Aligned Clifford sets.** For `g ≠ 0`, the form `twisted g₀ g₁ g` has a Clifford set `E` with
`I • D (1, 1, -1)` in `lorentz E` and `I • D (0, 0, I)` in `lorentz E` plus the real multiples of
`I • omega E` exactly when `g₀ * g₁ < 0`. -/
theorem exists_aligned_iff {g₀ g₁ : ℝ} {g : ℂ} (hg : g ≠ 0) :
    (∃ E, IsCliffordFor (twisted g₀ g₁ g) E ∧ I • D (1, 1, -1) ∈ lorentz E ∧
      ∃ B ∈ lorentz E, ∃ δ : ℝ, B + (δ : ℂ) • (I • omega E) = I • D (0, 0, I)) ↔
      g₀ * g₁ < 0 :=
  exists_aligned_iff_aux hg

/-- **Both signs occur.** For `g ≠ 0` and `g₀ * g₁ < 0`, the form `twisted g₀ g₁ g` has an aligned
Clifford set with coefficient `1 / 2` and one with coefficient `-(1 / 2)`. By `time_generator`
no other coefficient is possible. -/
theorem exists_aligned_both_delta {g₀ g₁ : ℝ} {g : ℂ} (hg : g ≠ 0) (h : g₀ * g₁ < 0) :
    (∃ E, IsCliffordFor (twisted g₀ g₁ g) E ∧ I • D (1, 1, -1) ∈ lorentz E ∧
      ∃ B ∈ lorentz E, B + ((1 / 2 : ℝ) : ℂ) • (I • omega E) = I • D (0, 0, I)) ∧
    (∃ E, IsCliffordFor (twisted g₀ g₁ g) E ∧ I • D (1, 1, -1) ∈ lorentz E ∧
      ∃ B ∈ lorentz E, B + ((-(1 / 2) : ℝ) : ℂ) • (I • omega E) = I • D (0, 0, I)) :=
  exists_aligned_both_delta_aux hg h

/-- **The Clifford map of the trace form.** For `g ≠ 0`, a real-linear map `γ` from `ℝ × ℝ × ℂ` to
the matrices self-adjoint for `twisted g₀ g₁ g`, with `γ x * γ x` equal to the trace of `x * x`
(namely `x₁ ^ 2 + x₂ ^ 2 + 2 * re (z ^ 2)`) times the identity, exists exactly when
`g₀ * g₁ < 0`. -/
theorem exists_clifford_map_iff (g₀ g₁ : ℝ) (g : ℂ) (hg : g ≠ 0) :
    (∃ γ : (ℝ × ℝ × ℂ) →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℂ,
      (∀ x, IsSelfAdjointFor (twisted g₀ g₁ g) (γ x)) ∧
        ∀ x, γ x * γ x =
          ((x.1 ^ 2 + x.2.1 ^ 2 + 2 * (x.2.2 ^ 2).re : ℝ) : ℂ) •
            (1 : Matrix (Fin 4) (Fin 4) ℂ)) ↔
      g₀ * g₁ < 0 :=
  exists_clifford_map_iff_aux g₀ g₁ g hg

/-- **The quartic `x⁴ = x + 1`, aligned.** For two distinct real roots `r₀, r₁` and any complex
root `z` (a real root is allowed), the form `twisted r₀ r₁ z` has aligned Clifford sets with both
coefficients. -/
theorem quartic_aligned {r₀ r₁ : ℝ} (h₀ : r₀ ^ 4 = r₀ + 1) (h₁ : r₁ ^ 4 = r₁ + 1)
    (hne : r₀ ≠ r₁) {z : ℂ} (hz : z ^ 4 = z + 1) :
    (∃ E, IsCliffordFor (twisted r₀ r₁ z) E ∧ I • D (1, 1, -1) ∈ lorentz E ∧
      ∃ B ∈ lorentz E, B + ((1 / 2 : ℝ) : ℂ) • (I • omega E) = I • D (0, 0, I)) ∧
    (∃ E, IsCliffordFor (twisted r₀ r₁ z) E ∧ I • D (1, 1, -1) ∈ lorentz E ∧
      ∃ B ∈ lorentz E, B + ((-(1 / 2) : ℝ) : ℂ) • (I • omega E) = I • D (0, 0, I)) :=
  quartic_aligned_both_delta h₀ h₁ hne (by rintro rfl; norm_num at hz)

end TwistedClifford
