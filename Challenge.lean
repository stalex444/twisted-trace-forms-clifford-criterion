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
* `IsSkewFor G X` is `Xᴴ * G + G * X = 0`: `X` lies in the Lie algebra of the unitary group of
  `G`. `IsUnitaryFor G U` is `Uᴴ * G * U = G`.
* `IsCliffordFamily E` asks for the squares and the anticommutation of a Clifford set, and for no
  form.
* `cprod E S`, for a set `S` of indices, is the product, in increasing order, of the `E i` with
  `i` in `S`; there are sixteen, and `cprod E ∅ = 1`. `omega E` is the fourfold product
  `E 0 * E 1 * E 2 * E 3`. `phase S` is `1` when `S` has two or three elements and `I` otherwise.
* `lorentz E` is the real span of the six products `E i * E j`, `i < j`; `ten E` is the real span
  of these six and the four products of three members. `etaR` is the real matrix
  `diag(1, 1, 1, -1)`.

This file compares exactly these thirty-one statements.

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
12. `cprod_basis`: every `4 × 4` complex matrix is a combination `∑ S, c S • cprod E S` of the
    sixteen products in exactly one way. Hypothesis: `E` is a Clifford family.
13. `trace_cprod`: `cprod E S` has trace `0`. Hypotheses: `E` is a Clifford family and `S ≠ ∅`.
14. `pauli`: two Clifford families `E`, `E'` are conjugate: there is `S` with `det S ≠ 0` and
    `E' i * S = S * E i` for every `i`.
15. `skew_iff`: `X` is skew for `G` exactly when `X = ∑ S, (c S * phase S) • cprod E S` with real
    `c S`: a real combination of the six products of two members, the four products of three,
    and `I` times the identity, the four members and the fourfold product. Hypotheses: `G ≠ 0`
    and `E` is a Clifford set for `G`; `G` need not be Hermitian.
16. `skew_trace_zero_iff`: in the same setting, `X` is skew for `G` and has trace `0` exactly
    when moreover `c ∅ = 0`: the real span of fifteen products, `6 + 4 + 4 + 1`.
17. `lorentz_action`: for a Clifford family `E` and `B` in `lorentz E` there is exactly one real
    matrix `A` with `Aᵀ * etaR + etaR * A = 0` and `B * E k - E k * B = ∑ l, A l k • E l` for
    every `k`.
18. `lorentz_action_surjective`: for a Clifford family `E`, each real `A` with
    `Aᵀ * etaR + etaR * A = 0` arises in statement 17 from exactly one `B` in `lorentz E`.
19. `ten_bracket`: for a Clifford family `E`, `X * Y - Y * X` lies in `ten E` whenever `X` and
    `Y` do.
20. `clifford_conj_unitary`: if `E` and `E'` are Clifford sets for the same `G`, there is `U`
    with `det U ≠ 0` and `Uᴴ * G * U = G` such that `E' i * U = U * E i` for every `i`, or
    `E' i * U = -(U * E i)` for every `i`. No hypothesis on `G`.
21. `clifford_not_conj_neg`: no `U` with `Uᴴ * G * U = G` has `E i * U = -(U * E i)` for every
    `i`. Hypotheses: `G ≠ 0` and `E` is a Clifford set for `G`.
22. `unitary_stabilizer`: if `Uᴴ * G * U = G` and `U` commutes with every `E i`, then `U = c • 1`
    with `‖c‖ = 1`. Hypotheses: `G ≠ 0` and `E` is a Clifford family; the `E i` need not be
    self-adjoint for `G`.
23. `skew_inter_iff_sharp`: the matrices skew for both `twisted a₀ a₁ a` and `twisted b₀ b₁ b`
    are exactly the `I • D x` if and only if `a₀ * b₁ ≠ a₁ * b₀` and `b * star a` is not real. No
    hypothesis; either form may be degenerate.
24. `selfAdjoint_inter_iff_sharp`: the matrices self-adjoint for both forms are exactly the
    `D x` if and only if the same two conditions hold. No hypothesis.
25. `torus_lorentz_dilation`: if `B + δ • (I • omega E) = I • D x` with `B` in `lorentz E` and
    `δ` real, then `x = (t, t, -t + v * I)` with `v = 2 * δ` or `v = -(2 * δ)`, and
    `B * B = (δ ^ 2 - t ^ 2) • 1 + (2 * δ * t) • omega E`. Hypothesis: `E` is a Clifford family;
    no form enters.
26. `torus_lorentz`: for a Clifford family `E`, if `I • D x` lies in `lorentz E` then
    `x = (t, t, -t)` for a real `t`.
27. `time_generator`: for a Clifford family `E`, if `B + δ • (I • omega E) = I • D (0, 0, v * I)`
    with `B` in `lorentz E` and `δ`, `v` real, then `4 * δ ^ 2 = v ^ 2` and
    `B * B = (v ^ 2 / 4) • 1`.
28. `exists_aligned_iff`: `twisted g₀ g₁ g` has a Clifford set `E` with `I • D (1, 1, -1)` in
    `lorentz E` and `I • D (0, 0, I) = B + δ • (I • omega E)` for some `B` in `lorentz E` and
    real `δ` (an aligned Clifford set) exactly when `g₀ * g₁ < 0`. Hypothesis: `g ≠ 0`.
29. `exists_aligned_both_delta`: `twisted g₀ g₁ g` has an aligned Clifford set with `δ = 1 / 2`
    and one with `δ = -(1 / 2)`. Hypotheses: `g ≠ 0` and `g₀ * g₁ < 0`. By statement 27 no other
    `δ` occurs.
30. `exists_clifford_map_iff`: a real-linear map `γ` from `ℝ × ℝ × ℂ` to the matrices, with every
    `γ x` self-adjoint for `twisted g₀ g₁ g` and
    `γ x * γ x = (x₁ ^ 2 + x₂ ^ 2 + 2 * re (z ^ 2)) • 1`, the trace of `x * x` in `ℝ × ℝ × ℂ`
    times the identity, exists exactly when `g₀ * g₁ < 0`. Hypothesis: `g ≠ 0`.
31. `quartic_aligned`: `twisted r₀ r₁ z` has aligned Clifford sets with `δ = 1 / 2` and with
    `δ = -(1 / 2)`. Hypotheses: `r₀ ≠ r₁` are real roots of `x⁴ = x + 1` and `z` is a complex
    root of it; `z` is not assumed non-real.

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
* Statements 12, 13 and 14 are Lemme 4, Lemme 3 and the "Théorème fondamental" of the same paper
  of Pauli, for four anticommuting matrices with squares `+1` (read as scanned text of the
  reprint; the README gives the read level); for squares `+1, -1, -1, -1`, statement 14 is in
  Theorem 2.2 of Sanders.
* Statements 15, 16 and 19: the Lie algebra of the group `{U : U‡ U = e}` in the complexified
  Clifford algebra is spanned by the elements of grades 2 and 3 and `i` times those of grades
  0, 1 and 4, and the grades 2 and 3 span the Lie algebra of the corresponding real group
  (D. S. Shirokov, in: Proceedings of the Nineteenth International Conference on Geometry,
  Integrability and Quantization (Sofia: Avangard Prima, 2018), 11–53, Section 5.4, Table 6,
  which gives no proof there); for the Dirac matrices, Proposition 2.2 of I. Todorov, Bulg. J.
  Phys. 38 (2011), 3–28, whose proof is left to the reader.
* Statements 17 and 18 are in Proposition 2.6 of Sanders, for squares `+1, -1, -1, -1`: the
  inverse of the derivative of the map to the Lorentz group is `λ ↦ ¼ λ^b_a g_b g^a`.
* Statements 20 and 22 have a special case in Theorem 3.5 of Sanders, where a positivity
  condition selects one class and an intertwiner `L` with `L* A' L = A` is unique up to a sign;
  statement 21 is in the remark after its proof (`γ₅* A₀ γ₅ = -A₀`), with the uniqueness of his
  Theorem 2.2. That the Clifford sets of one form make two classes under its unitary group,
  exchanged by `E ↦ -E`, was not found stated in the literature searched.
* For nonsingular forms, the inclusion in statements 23 and 24 (when the two conditions hold, a
  matrix self-adjoint for both forms is a `D x`) is a case of the canonical form of a matrix
  that is self-adjoint for two Hermitian forms (C. Mehl, V. Mehrmann and H. Xu, Electron. J.
  Linear Algebra 7 (2000), 112–151, Lemma 4.3 and Theorem 4.4; skew from self-adjoint by their
  Remark 4.1(3)). The statements with degenerate forms allowed, "exactly the `D x`" and the
  converse were not found stated in the literature searched.
* Statements 25 to 29 and 31 were not found stated in the literature searched. Three
  ingredients are in print: the classification up to conjugacy of the Cartan subalgebras of the
  real forms of type A III (M. Sugiura, J. Math. Soc. Japan 11 (1959), 374–434, Section 3) and
  of the maximal abelian subalgebras of `su(2, 2)` (M. A. del Olmo, M. A. Rodríguez and
  P. Winternitz, Fortschr. Phys. 44 (1996), 199–233, Table 1); the combinations
  `(i/2)(D ± M₋₊)` of the dilation with a Lorentz generator (V. M. Braun, G. P. Korchemsky and
  D. Müller, Prog. Part. Nucl. Phys. 51 (2003), 311–398, eq. (16)); and the form
  `z⁰ + z^j γ_0j`, `z = x + ωy`, `ω² = -1`, of an even element, so that a combination of the six
  squares to a real number plus a real multiple of `ω` (Todorov, eqs. (2.13)–(2.14)).
* Statement 30 is statement 4 restated by polarization.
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

/-- `X` is skew for the sesquilinear form with Gram matrix `G`: it lies in the Lie algebra of the
unitary group of `G`. -/
def IsSkewFor (G X : Matrix (Fin 4) (Fin 4) ℂ) : Prop := Xᴴ * G + G * X = 0

/-- `U` preserves the sesquilinear form with Gram matrix `G`. -/
def IsUnitaryFor (G U : Matrix (Fin 4) (Fin 4) ℂ) : Prop := Uᴴ * G * U = G

/-- Four pairwise anticommuting matrices with squares `eta i`; no form enters. -/
def IsCliffordFamily (E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  (∀ i, E i * E i = eta i • (1 : Matrix (Fin 4) (Fin 4) ℂ)) ∧
    ∀ i j, i ≠ j → E i * E j + E j * E i = 0

/-- The product, in increasing order, of the members of `E` with index in `S`. -/
def cprod (E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (S : Finset (Fin 4)) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  (if 0 ∈ S then E 0 else 1) * (if 1 ∈ S then E 1 else 1) * (if 2 ∈ S then E 2 else 1) *
    (if 3 ∈ S then E 3 else 1)

/-- The fourfold product `E 0 * E 1 * E 2 * E 3`. -/
def omega (E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  E 0 * E 1 * E 2 * E 3

/-- `1` on the products of two or three members, `I` on the others. -/
def phase (S : Finset (Fin 4)) : ℂ := if S.card = 2 ∨ S.card = 3 then 1 else I

/-- The real span of the six products `E i * E j`, `i < j`. -/
def lorentz (E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) : Submodule ℝ (Matrix (Fin 4) (Fin 4) ℂ) :=
  Submodule.span ℝ {M | ∃ i j, i < j ∧ M = E i * E j}

/-- The real span of the six products of two members and the four products of three. -/
def ten (E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) : Submodule ℝ (Matrix (Fin 4) (Fin 4) ℂ) :=
  Submodule.span ℝ {M | ∃ S : Finset (Fin 4), (S.card = 2 ∨ S.card = 3) ∧ M = cprod E S}

/-- The real diagonal matrix `diag(1, 1, 1, -1)`. -/
def etaR : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, 1, 1, -1]

end

end TwistedClifford

-- END DEFINITIONS

namespace TwistedClifford

open Matrix Complex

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

/-- **The sixteen products are a basis.** For a Clifford family, every `4 × 4` complex matrix is
a combination of the sixteen ordered products `cprod E S` in exactly one way. -/
theorem cprod_basis {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E)
    (X : Matrix (Fin 4) (Fin 4) ℂ) :
    ∃! c : Finset (Fin 4) → ℂ, X = ∑ S, c S • cprod E S := by
  sorry

/-- **Traces.** For a Clifford family, every product `cprod E S` with `S` nonempty has trace `0`. -/
theorem trace_cprod {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E)
    {S : Finset (Fin 4)} (hS : S ≠ ∅) : (cprod E S).trace = 0 := by
  sorry

/-- **Conjugacy of Clifford families.** Two Clifford families are conjugate by an invertible
matrix. -/
theorem pauli {E E' : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E)
    (h' : IsCliffordFamily E') :
    ∃ S : Matrix (Fin 4) (Fin 4) ℂ, S.det ≠ 0 ∧ ∀ i, E' i * S = S * E i := by
  sorry

/-- **The unitary Lie algebra.** Let `E` be a Clifford set for a nonzero `G`. A matrix is skew for
`G` exactly when it is a real combination of the six products of two members, the four products
of three, and `I` times the identity, the four members and the fourfold product. No Hermitian
hypothesis is made. -/
theorem skew_iff {G : Matrix (Fin 4) (Fin 4) ℂ} {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    (hne : G ≠ 0) (h : IsCliffordFor G E) (X : Matrix (Fin 4) (Fin 4) ℂ) :
    IsSkewFor G X ↔ ∃ c : Finset (Fin 4) → ℝ, X = ∑ S, ((c S : ℂ) * phase S) • cprod E S := by
  sorry

/-- **The fifteen.** In the setting of `skew_iff`, the matrices that are skew for `G` and have
trace `0` are the real combinations of the fifteen products other than the identity:
`6 + 4 + 4 + 1`. -/
theorem skew_trace_zero_iff {G : Matrix (Fin 4) (Fin 4) ℂ} {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    (hne : G ≠ 0) (h : IsCliffordFor G E) (X : Matrix (Fin 4) (Fin 4) ℂ) :
    (IsSkewFor G X ∧ X.trace = 0) ↔
      ∃ c : Finset (Fin 4) → ℝ, c ∅ = 0 ∧ X = ∑ S, ((c S : ℂ) * phase S) • cprod E S := by
  sorry

/-- **The action on the members.** For a Clifford family, the commutator with an element `B` of
`lorentz E` maps the real span of the members to itself, by one real matrix `A`, and `A` is skew
for `diag(1, 1, 1, -1)`. -/
theorem lorentz_action {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E)
    {B : Matrix (Fin 4) (Fin 4) ℂ} (hB : B ∈ lorentz E) :
    ∃! A : Matrix (Fin 4) (Fin 4) ℝ, Aᵀ * etaR + etaR * A = 0 ∧
      ∀ k, B * E k - E k * B = ∑ l, (A l k : ℂ) • E l := by
  sorry

/-- **Every skew matrix occurs once.** For a Clifford family, each real matrix `A` that is skew
for `diag(1, 1, 1, -1)` is the action of exactly one element of `lorentz E`. -/
theorem lorentz_action_surjective {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E)
    {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : Aᵀ * etaR + etaR * A = 0) :
    ∃! B : Matrix (Fin 4) (Fin 4) ℂ, B ∈ lorentz E ∧
      ∀ k, B * E k - E k * B = ∑ l, (A l k : ℂ) • E l := by
  sorry

/-- **The ten.** For a Clifford family, the real span of the six products of two members and the
four products of three is closed under the commutator. -/
theorem ten_bracket {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E)
    {X Y : Matrix (Fin 4) (Fin 4) ℂ} (hX : X ∈ ten E) (hY : Y ∈ ten E) :
    X * Y - Y * X ∈ ten E := by
  sorry

/-- **Clifford sets of one form.** Two Clifford sets `E`, `E'` for the same `G` are conjugate, up
to one overall sign, by an invertible matrix preserving `G`. No hypothesis is made on `G`. -/
theorem clifford_conj_unitary {G : Matrix (Fin 4) (Fin 4) ℂ}
    {E E' : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFor G E)
    (h' : IsCliffordFor G E') :
    ∃ U : Matrix (Fin 4) (Fin 4) ℂ, U.det ≠ 0 ∧ IsUnitaryFor G U ∧
      ((∀ i, E' i * U = U * E i) ∨ (∀ i, E' i * U = -(U * E i))) := by
  sorry

/-- **The sign is not removable.** A Clifford set for a nonzero `G` is not conjugate to its
negative by a matrix preserving `G`. -/
theorem clifford_not_conj_neg {G : Matrix (Fin 4) (Fin 4) ℂ}
    {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (hne : G ≠ 0) (h : IsCliffordFor G E) :
    ¬ ∃ U : Matrix (Fin 4) (Fin 4) ℂ, IsUnitaryFor G U ∧ ∀ i, E i * U = -(U * E i) := by
  sorry

/-- **The stabilizer.** A matrix that preserves a nonzero `G` and commutes with the four members
of a Clifford family is a scalar of absolute value `1`. -/
theorem unitary_stabilizer {G : Matrix (Fin 4) (Fin 4) ℂ}
    {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (hne : G ≠ 0) (h : IsCliffordFamily E)
    {U : Matrix (Fin 4) (Fin 4) ℂ} (hU : IsUnitaryFor G U) (hc : ∀ i, E i * U = U * E i) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ U = c • 1 := by
  sorry

/-- **Two twisted forms: the common skew operators.** The matrices skew for both
`twisted a₀ a₁ a` and `twisted b₀ b₁ b` are exactly the `I • D x` if and only if
`a₀ * b₁ ≠ a₁ * b₀` and `b * star a` is not real. No form is assumed nondegenerate. -/
theorem skew_inter_iff_sharp (a₀ a₁ b₀ b₁ : ℝ) (a b : ℂ) :
    (∀ X : Matrix (Fin 4) (Fin 4) ℂ,
      (IsSkewFor (twisted a₀ a₁ a) X ∧ IsSkewFor (twisted b₀ b₁ b) X) ↔
        ∃ x : ℝ × ℝ × ℂ, X = I • D x) ↔
      (a₀ * b₁ ≠ a₁ * b₀ ∧ (b * star a).im ≠ 0) := by
  sorry

/-- **Two twisted forms: the common self-adjoint operators.** The matrices self-adjoint for both
`twisted a₀ a₁ a` and `twisted b₀ b₁ b` are exactly the multiplications `D x` if and only if
`a₀ * b₁ ≠ a₁ * b₀` and `b * star a` is not real. -/
theorem selfAdjoint_inter_iff_sharp (a₀ a₁ b₀ b₁ : ℝ) (a b : ℂ) :
    (∀ X : Matrix (Fin 4) (Fin 4) ℂ,
      (IsSelfAdjointFor (twisted a₀ a₁ a) X ∧ IsSelfAdjointFor (twisted b₀ b₁ b) X) ↔
        ∃ x : ℝ × ℝ × ℂ, X = D x) ↔
      (a₀ * b₁ ≠ a₁ * b₀ ∧ (b * star a).im ≠ 0) := by
  sorry

/-- **The torus against the six and the fourfold product.** For a Clifford family, if an element
`B` of `lorentz E` plus `δ` times `I • omega E` equals `I • D x`, then `x = (t, t, -t + v * I)`
with `v = 2 * δ` or `v = -(2 * δ)`, and `B * B = (δ ^ 2 - t ^ 2) • 1 + (2 * δ * t) • omega E`. No
form enters. -/
theorem torus_lorentz_dilation {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E)
    {B : Matrix (Fin 4) (Fin 4) ℂ} (hB : B ∈ lorentz E) {δ : ℝ} {x : ℝ × ℝ × ℂ}
    (hx : B + (δ : ℂ) • (I • omega E) = I • D x) :
    x.1 = x.2.1 ∧ x.2.2.re = -x.1 ∧ (x.2.2.im = 2 * δ ∨ x.2.2.im = -(2 * δ)) ∧
      B * B = ((δ ^ 2 - x.1 ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) +
        ((2 * δ * x.1 : ℝ) : ℂ) • omega E := by
  sorry

/-- **The torus against the six.** For a Clifford family, an `I • D x` that lies in `lorentz E`
has `x = (t, t, -t)` for a real `t`. -/
theorem torus_lorentz {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E)
    {x : ℝ × ℝ × ℂ} (hx : I • D x ∈ lorentz E) : ∃ t : ℝ, x = (t, t, -(t : ℂ)) := by
  sorry

/-- **The imaginary direction of the complex place.** For a Clifford family, if an element `B` of
`lorentz E` plus `δ` times `I • omega E` equals `I • D (0, 0, v * I)`, then `4 * δ ^ 2 = v ^ 2`
and `B * B = (v ^ 2 / 4) • 1`. -/
theorem time_generator {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E)
    {B : Matrix (Fin 4) (Fin 4) ℂ} (hB : B ∈ lorentz E) {δ v : ℝ}
    (hx : B + (δ : ℂ) • (I • omega E) = I • D (0, 0, (v : ℂ) * I)) :
    4 * δ ^ 2 = v ^ 2 ∧ B * B = ((v ^ 2 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  sorry

/-- **Aligned Clifford sets.** For `g ≠ 0`, the form `twisted g₀ g₁ g` has a Clifford set `E` with
`I • D (1, 1, -1)` in `lorentz E` and `I • D (0, 0, I)` in `lorentz E` plus the real multiples of
`I • omega E` exactly when `g₀ * g₁ < 0`. -/
theorem exists_aligned_iff {g₀ g₁ : ℝ} {g : ℂ} (hg : g ≠ 0) :
    (∃ E, IsCliffordFor (twisted g₀ g₁ g) E ∧ I • D (1, 1, -1) ∈ lorentz E ∧
      ∃ B ∈ lorentz E, ∃ δ : ℝ, B + (δ : ℂ) • (I • omega E) = I • D (0, 0, I)) ↔
      g₀ * g₁ < 0 := by
  sorry

/-- **Both signs occur.** For `g ≠ 0` and `g₀ * g₁ < 0`, the form `twisted g₀ g₁ g` has an aligned
Clifford set with coefficient `1 / 2` and one with coefficient `-(1 / 2)`. By `time_generator`
no other coefficient is possible. -/
theorem exists_aligned_both_delta {g₀ g₁ : ℝ} {g : ℂ} (hg : g ≠ 0) (h : g₀ * g₁ < 0) :
    (∃ E, IsCliffordFor (twisted g₀ g₁ g) E ∧ I • D (1, 1, -1) ∈ lorentz E ∧
      ∃ B ∈ lorentz E, B + ((1 / 2 : ℝ) : ℂ) • (I • omega E) = I • D (0, 0, I)) ∧
    (∃ E, IsCliffordFor (twisted g₀ g₁ g) E ∧ I • D (1, 1, -1) ∈ lorentz E ∧
      ∃ B ∈ lorentz E, B + ((-(1 / 2) : ℝ) : ℂ) • (I • omega E) = I • D (0, 0, I)) := by
  sorry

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
      g₀ * g₁ < 0 := by
  sorry

/-- **The quartic `x⁴ = x + 1`, aligned.** For two distinct real roots `r₀, r₁` and any complex
root `z` (a real root is allowed), the form `twisted r₀ r₁ z` has aligned Clifford sets with both
coefficients. -/
theorem quartic_aligned {r₀ r₁ : ℝ} (h₀ : r₀ ^ 4 = r₀ + 1) (h₁ : r₁ ^ 4 = r₁ + 1)
    (hne : r₀ ≠ r₁) {z : ℂ} (hz : z ^ 4 = z + 1) :
    (∃ E, IsCliffordFor (twisted r₀ r₁ z) E ∧ I • D (1, 1, -1) ∈ lorentz E ∧
      ∃ B ∈ lorentz E, B + ((1 / 2 : ℝ) : ℂ) • (I • omega E) = I • D (0, 0, I)) ∧
    (∃ E, IsCliffordFor (twisted r₀ r₁ z) E ∧ I • D (1, 1, -1) ∈ lorentz E ∧
      ∃ B ∈ lorentz E, B + ((-(1 / 2) : ℝ) : ℂ) • (I • omega E) = I • D (0, 0, I)) := by
  sorry

end TwistedClifford
