# Clifford sets for the twisted trace forms on ℂ⁴

**Which multiplication operators can be built from a Clifford family?** In the matrix model
of ℝ × ℝ × ℂ, statements 25–29 and 31 give a restriction and show when it is attained.
For researchers studying spin representations and Cartan subalgebras of su(2, 2), the point
is that the multiplication operators are fixed in advance. A change of basis that simplifies
the Clifford generators need not preserve those operators.

Write D(x₁, x₂, z) = diag(x₁, x₂, z, conj z). Let B range over the real span of the six
pairwise products of an ordered Clifford family of signature (3, 1), and let ω be its
fourfold product. For **every** such family, i·D(x) can belong to this span only on the
line x = (t, t, −t). In the direction i·D(0, 0, i), any decomposition B + δ·iω with real δ
forces δ = ±½ and B² = ¼·1. For a twisted form with nonzero complex entry, an aligned
family realizing both directions exists exactly when the two real entries have opposite
signs. Both coefficients occur across families, including for the quartic example.
The classification of the forms alone does not specify how the fixed operators sit in
the Clifford basis. Section 3 compares this result with the literature.

A quartic number field K with two real places and one complex place embeds into ℂ⁴ by a ↦ (σ₁a,
σ₂a, σ₃a, conj σ₃a). Multiplication by a field element is then a diagonal matrix, and the Hermitian
forms compatible with these multiplications are the twisted trace forms Tr(a · x · σ(y)), a ∈ K ⊗ ℝ
= ℝ × ℝ × ℂ, where σ is complex conjugation on K ⊗ ℂ = ℂ⁴ (in these coordinates it conjugates the
entries and exchanges the last two). In coordinates such a form is

  twisted g₀ g₁ g = diag(g₀, g₁) ⊕ [[0, g], [conj g, 0]],  g₀, g₁ real, g complex.

A **Clifford set** for a matrix G is four matrices E₀, E₁, E₂, E₃, each self-adjoint for G (Eᴴ G =
G E), pairwise anticommuting, with squares +1, +1, +1, −1. A matrix X is **skew** for G when Xᴴ G +
G X = 0; the skew matrices are the Lie algebra of the unitary group of G. Three more objects are
used throughout:

* the **torus** D: for x = (x₁, x₂, z) in ℝ × ℝ × ℂ, D(x) = diag(x₁, x₂, z, conj z) is the matrix
  of multiplication by x. Every D(x) is self-adjoint for every twisted trace form, and the i·D(x),
  which are skew for every twisted trace form, are the Lie algebra of the torus of the unitary
  group of a nondegenerate one; "the torus" below means these;
* **the six**: the real span of the six products EᵢEⱼ, i < j, of two members of a Clifford set;
* the **fourfold product** ω = E₀E₁E₂E₃. It squares to −1, anticommutes with each Eᵢ and commutes
  with the six, so that iω squares to +1.

This repository proves, in Lean 4 with Mathlib:

* **The unitary Lie algebra in the Clifford basis** (statements 12 to 19). The sixteen ordered
  products of four matrices with the relations of a Clifford set are a basis of the 4 × 4 complex
  matrices, the fifteen other than the identity have trace 0, and two such sets of four are
  conjugate (Pauli's theorem). If G ≠ 0 has a Clifford set, a matrix is skew for G exactly when it
  is a real combination of the six products of two members, the four products of three, and i times
  the identity, the four members and ω; the skew matrices of trace 0 are the real span of the
  fifteen, 6 + 4 + 4 + 1. The commutator with an element of the six maps the span of the members to
  itself by a real matrix that is skew for diag(1, 1, 1, −1), and every such matrix arises from
  exactly one element of the six. The span of the six and the four products of three is closed
  under the commutator.
* **Two classes** (statements 20 to 22). Two Clifford sets E, E′ of one form G are conjugate by an
  invertible matrix U preserving G, up to one overall sign: E′ᵢU = UEᵢ for every i, or E′ᵢU = −UEᵢ
  for every i. For G ≠ 0 the sign cannot be removed: no matrix preserving G conjugates a Clifford
  set to its negative. A matrix that preserves G ≠ 0 and commutes with the four members is a scalar
  of absolute value 1. Together: the Clifford sets of a nonzero form that has one make exactly two
  classes under the unitary group of the form, exchanged by E ↦ −E, and the stabilizer of a
  Clifford set is the unit scalars.
* **Two forms** (statements 23 and 24). The matrices skew for two twisted trace forms
  `twisted a₀ a₁ a` and `twisted b₀ b₁ b` at once are exactly the i·D(x), and the matrices
  self-adjoint for both are exactly the D(x), if and only if a₀b₁ ≠ a₁b₀ and b · conj a is not
  real. Neither form is assumed nondegenerate.
* **The torus against the six and the fourfold product** (statements 25 to 29). For any four
  matrices with the relations of a Clifford set (no form enters), if B is in the six, δ is real and
  B + δ·iω = i·D(x), then x = (t, t, −t + iv) with v = 2δ or v = −2δ, and B² = (δ² − t²) + 2δt·ω.
  In particular an i·D(x) that lies in the six has x = (t, t, −t), and if B + δ·iω = i·D(0, 0, iv)
  then 4δ² = v² and B² = v²/4. A twisted trace form with g ≠ 0 has a Clifford set with i·D(1, 1,
  −1) in the six and i·D(0, 0, i) in the span of the six and iω (an **aligned** Clifford set)
  exactly when g₀g₁ < 0, and then it has one with δ = ½ and one with δ = −½.
* **The criterion** (statements 1 to 8 and 30). The Hermitian matrices G with D(x)ᴴ G = G D(x) for
  every x are the twisted trace forms. A twisted trace form with g ≠ 0 has a Clifford set **exactly
  when g₀g₁ < 0**, that is, when the twist has opposite signs at the two real places; exactly then
  there is a real-linear map γ from ℝ × ℝ × ℂ into the matrices self-adjoint for the form with
  γ(x)² = tr(x²) · 1, a Clifford map of the trace form of the algebra. A Clifford set fixes a
  nonzero Hermitian form up to a real scale; a matrix commuting with the four matrices is a scalar;
  a form with a Clifford set is zero or nondegenerate.
* **The quartic** (statements 9 to 11 and 31). For x⁴ = x + 1, whose two real roots have opposite
  signs, the form twisted by the roots has a Clifford set, and aligned ones with δ = ½ and with δ =
  −½; the untwisted form `twisted 1 1 1` has none.

In the usual names: a nonzero Hermitian form with a Clifford set has signature (2, 2) (section 3),
so its skew matrices of trace 0, the span of the fifteen, are the conformal algebra su(2, 2).
Inside it the six are a Lorentz algebra so(3, 1): they act on the span of the members exactly as
the matrices skew for diag(1, 1, 1, −1) (statements 17 and 18). The generator iω commutes with the
six and squares to +1; it is the generator called the dilation in Steinacker and Tran
(arXiv:2312.16110, eqs. (3.4)–(3.5)), the one place read that gives it this name. These names are
not formalized: the compared statements are about real spans of matrices (section 3, "What is not
formalized"). In these terms statements 25 to 27 give: the multiplication torus contains at most
one element of the Lorentz algebra up to scale, i·D(1, 1, −1), whose square is negative (a
rotation); it contains no element of the six with positive square and no nonzero multiple of iω;
and the direction i·D(0, 0, i), when it lies in the span of the six and iω, is B ± ½·iω with B in
the six and B² = ¼.

The entry is **source-based**. The basis, the traces and the conjugacy theorem are Pauli's (1936);
the scalar commutant and the uniqueness of the form are classical facts about the Dirac matrices;
the unitary Lie algebra in the Clifford basis is stated in the literature, without proof in the
sources read; the action of the six is in the literature; the description of the compatible forms
is the case of fixed algebra ℝ × ℝ × ℂ of a known result. All are proved here independently, with
explicit 4 × 4 matrices. Not found stated in the literature searched (section 3 says what was
searched): the criterion in terms of the two real entries, with the quartic instance (statements
4, 8, 9, 10); the two classes under the unitary group of the form (statements 20 to 22 taken
together); "exactly the torus" for two forms, with its converse (statements 23, 24); and the torus
against the six and the fourfold product (statements 25 to 29 and 31).

The criterion joins two results printed separately: the Hermitian forms compatible with a maximal
torus of a unitary group are scaled trace forms (Bayer-Fluckiger–Lee–Parimala, after
Prasad–Rapinchuk for symmetric bilinear forms), and the Hermitian form of a spinor module is
neutral in indefinite signature (Besnard–Bizi, Proposition 8, which they call implicit in Robinson
1988). For the torus of a quartic field with two real places it says which compatible forms are
spinor forms for a Clifford set of signature (3, 1).

## 1. The compared statements (namespace `TwistedClifford`)

No number field appears in the statements: they are about `Matrix (Fin 4) (Fin 4) ℂ` and the roots
of x⁴ = x + 1. `Challenge.lean` carries the definitions and imports Mathlib only.

* `D x`, for x = (x₁, x₂, z) in ℝ × ℝ × ℂ, is the diagonal matrix with entries x₁, x₂, z, conj z.
* `IsTwisted G` says that G vanishes off the entries (0,0), (1,1), (2,3), (3,2).
* `IsSelfAdjointFor G E` is `Eᴴ * G = G * E`.
* `IsCliffordFor G E` says that E is a Clifford set for G; `eta i` is the sign of the square of
  `E i`.
* `IsSkewFor G X` is `Xᴴ * G + G * X = 0`; `IsUnitaryFor G U` is `Uᴴ * G * U = G`.
* `IsCliffordFamily E` asks for the squares and the anticommutation of a Clifford set, and for no
  form.
* `cprod E S`, for a set S of indices, is the product, in increasing order, of the `E i` with i in
  S: sixteen products, with `cprod E ∅ = 1`. `omega E` is the fourfold product ω. `phase S` is 1
  when S has two or three elements and i otherwise.
* `lorentz E` is the six, the real span of the products `E i * E j`, i < j. `ten E` is the real
  span of the six and the four products of three members. `etaR` is the real matrix diag(1, 1, 1,
  −1).

1. `torus_comm_iff`: (D x)ᴴ G = G (D x) for every x exactly when `IsTwisted G`. No hypothesis; G
   need not be Hermitian.
2. `isTwisted_iff_exists_twisted`: for Hermitian G, `IsTwisted G` exactly when G =
   `twisted g₀ g₁ g` for some real g₀, g₁ and complex g.
3. `exists_timelike_iff`: if g₀ ≠ 0 or g₁ ≠ 0, a matrix E, self-adjoint for `twisted g₀ g₁ g`, with
   E² = −1 exists exactly when g₀g₁ < 0. Here g may be 0.
4. `exists_clifford_iff`: if g ≠ 0, `twisted g₀ g₁ g` has a Clifford set exactly when g₀g₁ < 0.
5. `clifford_eq_zero_of_det_eq_zero`: a matrix G with a Clifford set and det G = 0 is 0. G need not
   be Hermitian.
6. `commutant_scalar`: a matrix commuting with four pairwise anticommuting 4 × 4 complex matrices
   with squares +1, +1, +1, −1 is a scalar matrix. No form is involved.
7. `form_unique`: if E is a Clifford set for a nonzero Hermitian G, and each E i is self-adjoint
   for a Hermitian G′, then G′ = cG for a real c.
8. `torus_clifford_iff`: a nonzero Hermitian G satisfies (D x)ᴴ G = G (D x) for every x and has a
   Clifford set exactly when G = `twisted g₀ g₁ g` with g ≠ 0 and g₀g₁ < 0.
9. `quartic_tick_clifford`: for two distinct real roots r₀, r₁ of x⁴ = x + 1 and any complex root
   z, `twisted r₀ r₁ z` has a Clifford set.
10. `not_clifford_untwisted`: `twisted 1 1 1` has no Clifford set.
11. `exists_quartic_roots`: non-vacuity for statement 9; x⁴ = x + 1 has two distinct real roots and
    a complex root with nonzero imaginary part.
12. `cprod_basis`: for a Clifford family E, every 4 × 4 complex matrix is a combination of the
    sixteen products `cprod E S` in exactly one way.
13. `trace_cprod`: for a Clifford family, `cprod E S` has trace 0 when S is nonempty.
14. `pauli`: two Clifford families E, E′ are conjugate: there is S with det S ≠ 0 and E′ᵢS = SEᵢ
    for every i.
15. `skew_iff`: if E is a Clifford set for G ≠ 0, a matrix X is skew for G exactly when X is the
    sum over S of c(S) · `phase S` · `cprod E S` with real c(S): a real combination of the six
    products of two members, the four products of three, and i times the identity, the four members
    and ω. G need not be Hermitian.
16. `skew_trace_zero_iff`: in the same setting, X is skew for G and has trace 0 exactly when
    moreover c(∅) = 0: the real span of fifteen products, 6 + 4 + 4 + 1.
17. `lorentz_action`: for a Clifford family E and B in `lorentz E` there is exactly one real 4 × 4
    matrix A with Aᵀη + ηA = 0, η = diag(1, 1, 1, −1), such that BEₖ − EₖB is the sum over l of
    AₗₖEₗ for every k.
18. `lorentz_action_surjective`: for a Clifford family, each real A with Aᵀη + ηA = 0 arises in
    statement 17 from exactly one B in `lorentz E`.
19. `ten_bracket`: for a Clifford family, XY − YX is in `ten E` when X and Y are.
20. `clifford_conj_unitary`: if E and E′ are Clifford sets for the same G, there is U with det U ≠
    0 and Uᴴ G U = G such that E′ᵢU = UEᵢ for every i, or E′ᵢU = −UEᵢ for every i. No hypothesis on
    G.
21. `clifford_not_conj_neg`: if E is a Clifford set for G ≠ 0, no U with Uᴴ G U = G has EᵢU = −UEᵢ
    for every i.
22. `unitary_stabilizer`: if G ≠ 0, E is a Clifford family, Uᴴ G U = G and U commutes with every
    Eᵢ, then U = c · 1 with |c| = 1. The Eᵢ need not be self-adjoint for G.
23. `skew_inter_iff_sharp`: the matrices skew for both `twisted a₀ a₁ a` and `twisted b₀ b₁ b` are
    exactly the i·D(x) if and only if a₀b₁ ≠ a₁b₀ and b · conj a is not real. No hypothesis; either
    form may be degenerate.
24. `selfAdjoint_inter_iff_sharp`: the matrices self-adjoint for both forms are exactly the D(x) if
    and only if the same two conditions hold. No hypothesis.
25. `torus_lorentz_dilation`: for a Clifford family E, B in `lorentz E` and real δ, if B + δ·iω =
    i·D(x) then x = (t, t, −t + iv) with v = 2δ or v = −2δ, and B² = (δ² − t²) · 1 + 2δt · ω. No
    form enters.
26. `torus_lorentz`: for a Clifford family, if i·D(x) is in `lorentz E` then x = (t, t, −t) for a
    real t. This is the case δ = 0 of statement 25.
27. `time_generator`: for a Clifford family, B in `lorentz E` and real δ, v, if B + δ·iω = i·D(0,
    0, iv) then 4δ² = v² and B² = (v²/4) · 1. This is the case x = (0, 0, iv) of statement 25.
28. `exists_aligned_iff`: if g ≠ 0, `twisted g₀ g₁ g` has a Clifford set E with i·D(1, 1, −1) in
    `lorentz E` and i·D(0, 0, i) = B + δ·iω for some B in `lorentz E` and real δ (an aligned
    Clifford set) exactly when g₀g₁ < 0. The "if" half follows from statement 29.
29. `exists_aligned_both_delta`: if g ≠ 0 and g₀g₁ < 0, `twisted g₀ g₁ g` has an aligned Clifford
    set with δ = ½ and one with δ = −½. By statement 27 no other δ occurs.
30. `exists_clifford_map_iff`: if g ≠ 0, a real-linear map γ from ℝ × ℝ × ℂ to the 4 × 4 matrices,
    with every γ(x) self-adjoint for `twisted g₀ g₁ g` and γ(x)² = (x₁² + x₂² + 2 Re z²) · 1,
    exists exactly when g₀g₁ < 0. The quadratic form is the trace of x² in ℝ × ℝ × ℂ: this is
    statement 4 in the form of a Clifford map of the trace form of the algebra.
31. `quartic_aligned`: for two distinct real roots r₀, r₁ of x⁴ = x + 1 and any complex root z,
    `twisted r₀ r₁ z` has aligned Clifford sets with δ = ½ and with δ = −½. z is not assumed
    non-real.

For G = 0 every matrix is self-adjoint, so the zero matrix has a Clifford set; that is why
statements 7 and 8 assume G ≠ 0 and statement 5 concludes G = 0. For a like reason (every matrix
is skew for the zero matrix and preserves it) statements 15, 16, 21 and 22 assume G ≠ 0; statement
20 holds for G = 0 as well.

## 2. The proofs

**Statements 1 and 2.** Entry by entry: (D x)ᴴ G = G (D x) says (conj dᵢ − dⱼ) Gᵢⱼ = 0 for the
diagonal entries d of D x, and conj dᵢ = dⱼ for every x exactly at the four positions of the
pattern. One generic x suffices (`torus_comm_iff_single`, not compared). For Hermitian G the two
surviving diagonal entries are real and G₃₂ = conj G₂₃, which is statement 2
(`isTwisted_iff_exists_twisted_aux`).

**Existence (statements 3, 4, 9).** For `twisted 1 (−1) 1` there is an explicit Clifford set with
entries in ℚ(i) (`canE`, `canE_clifford`), checked by matrix computation. If Sᴴ G S = G′ with S
invertible, then E ↦ S E S⁻¹ carries a Clifford set for G′ to one for G (`clifford_conj`). For g₀ >
0 > g₁ and g ≠ 0 the diagonal matrix S = diag(1/√g₀, 1/√(−g₁), 1, 1/g) satisfies Sᴴ ·
`twisted g₀ g₁ g` · S = `twisted 1 (−1) 1` (`scaleMat`, `scaleMat_congr`); for g₀ < 0 < g₁ the
permutation matrix exchanging the two real coordinates reduces to that case (`swapMat`,
`exists_clifford_of_neg_pos`). For statement 3 the explicit matrix E = [[0, b], [c, 0]] ⊕ diag(i,
−i), with b = √(−g₀g₁)/g₀ and c = √(−g₀g₁)/g₁, is given (`timelikeMat`,
`exists_timelike_of_mul_neg`); it needs no hypothesis on g.

**Non-existence (statements 3, 4, 10).** If E is self-adjoint for G and E² = −1, then Eᴴ G E = −G,
so the form takes opposite values at u and Eu. When g₀, g₁ > 0 there is a vector u in the span of
the two real coordinates, with positive value, for which Eu satisfies (Eu)₂ = g · (Eu)₃
(coordinates numbered 0 to 3, as for the entries of G); on such vectors the form is nonnegative, a
contradiction. The case g₀, g₁ < 0 follows by replacing G with −G. In statement 3, when one of g₀,
g₁ is zero, the same argument is run with a vector u whose coordinate at the zero entry vanishes
and which satisfies u₂ = g · u₃ (`no_timelike_zero_pos`, `no_timelike_zero_left`,
`no_timelike_zero_right`). In statement 4, when g₀ or g₁ is zero the form is nonzero with
determinant 0, so it has no Clifford set by statement 5 (`exists_clifford_iff_of_g`). For
statements 4 and 10 the operator E is the generator E₃.

**The scalar commutant (statement 6).** Put A = E₀, K = E₂E₃, B = E₁ and L = i·E₁E₂. Then A and K
are commuting involutions, B anticommutes with A and commutes with K, and L commutes with A and
anticommutes with K. An eigenvector of X is refined to a joint eigenvector w of A and K in the same
eigenspace of X (`refine_eig`); the vectors w, Bw, Lw, BLw are eigenvectors of A + 2K with four
distinct eigenvalues, hence a basis of ℂ⁴, and X acts on each by the same scalar (`scalar_of_four`,
`commutant_scalar_aux`).

**Zero or nondegenerate (statement 5).** The kernel of G is stable under every operator that is
self-adjoint for G. The argument of statement 6, run inside the kernel, shows that a nonzero kernel
contains a basis.

**Uniqueness (statement 7).** By statement 5, G is invertible. Then G⁻¹G′ commutes with every E i,
so it is a scalar c by statement 6, and c is real because G and G′ are Hermitian.

**The joined statement (8)** is statements 1, 2, 4 and 5 together.

**The quartic (statements 9, 11).** For distinct real roots, (r₀ + r₁)(r₀² + r₁²) = 1, so r₀ + r₁ >
0; a nonnegative root is greater than 1, so two nonnegative roots would make the left side greater
than 1; hence r₀r₁ < 0 (`quartic_roots_mul_neg`). A complex root is nonzero. The real roots exist
by the intermediate value theorem; a non-real root is a root of x² + (r₀ + r₁)x + (r₀ + r₁)² −
r₀r₁, the quadratic factor complementary to the two real roots, whose discriminant 4r₀r₁ − 3(r₀ +
r₁)² is negative (`quartic_nonreal_root`).

**The traces and the basis (statements 13, 12).** A matrix that anticommutes with an invertible
matrix has trace 0 (`trace_zero_of_anti`), and for every nonempty S some member anticommutes with
`cprod E S`: a member outside S when S has an odd number of elements, a member of S when it has an
even number. In the same way the product of `cprod E S` and `cprod E T` has trace 0 for S ≠ T
(`trace_mul_cprod`, 256 cases), while each product squares to 1 or −1 (`cprod_sq`). Multiplying a
vanishing combination by each product in turn and taking the trace shows that the sixteen products
are linearly independent (`cprod_indep`), and sixteen independent matrices span the 16-dimensional
space of 4 × 4 matrices.

**Pauli's theorem (statement 14).** P = i·E₀E₁ and R = E₂E₃ are commuting involutions; E₀
anticommutes with P and commutes with R, and E₂ commutes with P and anticommutes with R. So there
is a joint eigenvector w with Pw = w and Rw = w (`joint_one`), and w, E₀w, E₂w, E₀E₂w are joint
eigenvectors with four different pairs of eigenvalues, hence a basis (`joint_basis`). In this basis
the four members have fixed matrices, the same for every Clifford family (`stdM`, `normal_form`):
Pw = w and Rw = w give E₁w = −i·E₀w and E₃w = E₂w, and the relations give the rest. Two families
are both conjugate to this standard family, hence to each other.

**The unitary Lie algebra (statements 15, 16).** For a Clifford set of G, passing a product through
the form reverses it: (`cprod E S`)ᴴ G = ε(S) · G · `cprod E S`, where ε(S) is −1 when S has two or
three elements and +1 otherwise, the sign of reversing the order of the product (`cprod_adj`).
Write X as the sum of d(S) · `cprod E S` by statement 12. A nonzero G with a Clifford set is
invertible (statement 5), so X is skew for G exactly when conj d(S) · ε(S) + d(S) = 0 for every S
(`skew_coeff`): d(S) is real when S has two or three elements and purely imaginary otherwise. That
is statement 15. By statement 13 the trace of X is 4 · d(∅), which gives statement 16. No Hermitian
hypothesis is used.

**The action of the six (statements 17, 18).** The commutator of EᵢEⱼ with a member is 0 or ±2
times a member, and the six real matrices that record this are skew for diag(1, 1, 1, −1)
(`lorentz_gen_01` to `lorentz_gen_23`); the matrix A is unique because the members are linearly
independent (`gen_indep`). Conversely a real matrix A that is skew for diag(1, 1, 1, −1) is
determined by its six entries above the diagonal, and the element of the six with half these
entries, with signs, as coefficients acts by A (`lorentz_surj_exists`). Two elements of the six
with the same action differ by a matrix commuting with the four members, a scalar by statement 6,
and an element of the six has trace 0.

**The ten (statement 19).** The commutator of two of the ten products of two or three members is 0
or ±2 times one of the ten (`ten_gen`, 100 pairs), and the commutator is bilinear.

**Two classes (statements 20, 21, 22).** Let E, E′ be Clifford sets of a nonzero Hermitian G. By
statement 14 there is an invertible S with E′ᵢS = SEᵢ. The form Sᴴ G S is Hermitian and the Eᵢ are
self-adjoint for it, so Sᴴ G S = cG with c real by statement 7, and c ≠ 0. If c > 0, a real
multiple of S preserves G. If c < 0, use Sω: ω is self-adjoint for G and ω² = −1, so (Sω)ᴴ G (Sω) =
−cG, a real multiple of Sω preserves G, and since ω anticommutes with each member it gives the
second alternative (`clifford_conj_unitary_aux`). The hypotheses on G are then removed: a nonzero G
with a Clifford set is a complex multiple of a Hermitian form, because the Eᵢ are also self-adjoint
for Gᴴ, so that Gᴴ = νG by the scalar commutant (`extC_hermitian_multiple`); and for G = 0 the
matrix S itself will do (`clifford_conj_unitary_aux'`). For statement 21, if EᵢU = −UEᵢ for every i
then ωU commutes with the members, so U = −cω for a scalar c, and Uᴴ G U = −|c|²G, which is not G.
For statement 22, U is a scalar c by statement 6 and Uᴴ G U = |c|²G.

**Two forms (statements 23, 24).** For G = `twisted g₀ g₁ g` the condition Xᴴ G + G X = 0, entry by
entry, couples each entry (i, j) of X with the conjugate of the entry (j′, i′), where ′ exchanges
the indices 2 and 3 (`extB_skew_eqs`). For two forms, each such pair with i ≠ j solves a
homogeneous 2 × 2 linear system whose determinant is one of a₀b₁ − a₁b₀, a₀b − b₀a, a₁b − b₁a, a ·
conj b − b · conj a, or a conjugate of one of these.
All are nonzero when a₀b₁ ≠ a₁b₀ and b · conj a is not real, so X is diagonal, and the diagonal
equations make it an i·D(x) (`extB_skew_inter`). Conversely, if a₀b₁ = a₁b₀ there is a nonzero
matrix supported on the entries (0,1) and (1,0) that is skew for both forms, and if b · conj a is
real there is one supported on the entry (3,2) (`skew_inter_iff_sharp_aux`). The self-adjoint
statement follows through X ↦ iX (`selfAdjoint_inter_iff_sharp_aux`).

**The torus against the six and the fourfold product (statements 25, 26, 27).** Let B be in the
six. Then B² = α + βω with α, β real (`extB_biv_sq`), ω² = −1, and ω commutes with B. If B + δ·iω =
i·D(x), then D(x) = −iB + δω, and squaring gives D(x)² = (δ² − α) − βω + 2δ·D(x)ω; multiplying by ω
gives D(x)²ω = (δ² − α)ω + β − 2δ·D(x). Since D(x) is diagonal, the diagonal entries of these two
identities involve only a diagonal entry d of D(x) and the corresponding diagonal entry of ω;
eliminating the latter gives (d² − (δ² − α))² = −(2δd − β)² (`extB_diag`). At the two real places d
is real, so a square that is ≥ 0 equals a square that is ≤ 0 and both vanish: α = δ² − x₁², β =
2δx₁ and x₂² = x₁². The six and ω have trace 0, so the trace of the hypothesis gives x₁ + x₂ + 2 Re
z = 0. At the complex place the identity becomes (z − x₁)²((z + x₁)² + 4δ²) = 0.
If z = x₁, the trace gives x₂ = −3x₁, so x₂² = x₁² forces x = 0. Now B = −δ·iω,
hence Bω = δ·i·1. Since Bω lies in the six, its trace vanishes, forcing δ = 0
(`extB_delta_zero`). Otherwise Re z = −x₁, Im z = ±2δ and x₂ = x₁
(`extB_dilation_core`). Statement 26 is
the case δ = 0 and statement 27 the case x = (0, 0, iv). Only the relations of a Clifford family
are used, and the signs of the squares matter: for four anticommuting matrices with squares +1 the
conclusion of statement 26 fails (`torus_lorentz_needs_signature`).

**Aligned Clifford sets (statements 28, 29, 31).** For the explicit Clifford set `canE` of
`twisted 1 (−1) 1`, E₀E₁ = i·D(1, 1, −1) and −½E₂E₃ − ½·iω = i·D(0, 0, i) (`extB_can01`,
`extB_can_time`). The congruences used for statement 4, a diagonal scaling and the exchange of the
two real coordinates, commute with D(1, 1, −1) and D(0, 0, i), so the Clifford set they give for
`twisted g₀ g₁ g` is aligned as well (`extB_aligned_conj`, `exists_aligned`). The "only if" half of
statement 28 is statement 4. Exchanging the first two members of a Clifford set keeps the six and
changes ω to −ω, hence δ to −δ (`extC_flip_eq`), and δ = ±½ by statement 27 with v = 1
(`aligned_delta_eq`); that is statement 29. Statement 31 follows from it as statement 9 follows
from statement 4.

**The Clifford map (statement 30).** For a Clifford set, γ(x) = x₁E₀ + x₂E₁ + √2 · Re z · E₂ + √2 ·
Im z · E₃ has γ(x)² = (x₁² + x₂² + 2 Re z²) · 1 (`extB_map_of_clifford`). Conversely, polarizing
γ(x)² = q(x) · 1 gives γ(x)γ(y) + γ(y)γ(x) = 0 for q-orthogonal x and y, so γ(1, 0, 0), γ(0, 1, 0),
γ(0, 0, 1)/√2 and γ(0, 0, i)/√2 are a Clifford set (`extB_clifford_of_map`). Statement 4 does the
rest.

**Controls for statements 1 to 11 (not compared, `TwistedClifford/Controls.lean`).** Statement 2
fails without the Hermitian hypothesis (`isTwisted_iff_exists_twisted_needs_hG`); statement 6 fails
when any one of the four commutation hypotheses is dropped (`commutant_scalar_needs_each`);
statement 4 fails for g = 0 (`exists_clifford_iff_needs_hg`); statement 3 fails for g₀ = g₁ = 0
(`exists_timelike_iff_needs_a_real_place`); statement 7 fails for G = 0 and without either
Hermitian hypothesis (`form_unique_needs_det`, `form_unique_needs_hG`, `form_unique_needs_hG'`);
statement 8 fails for G = 0 and without the Hermitian hypothesis (`torus_clifford_iff_needs_hdet`,
`torus_clifford_iff_needs_hG`).

**Controls for statements 12 to 31 (not compared, `TwistedClifford/ControlsExt.lean`).** The file
has 120 theorems and 14 definitions. The 46 theorems with `_needs_` in the name are
counterexamples: explicit data satisfying the other hypotheses of a statement, or of its
one-direction form in the library, for which its conclusion fails. The two halves of the
hypothesis "Clifford family", the squares and the anticommutation, are deleted separately in
statements 12, 13, 14, 17, 18, 19, 25 and 27, and the anticommutation in statement 26. The
hypothesis G ≠ 0 is needed in statements 15, 16, 21 and 22
(`skew_iff_needs_hne`, `skew_trace_zero_iff_needs_hne`, `clifford_not_conj_neg_needs_hne`,
`unitary_stabilizer_needs_hne`), and statement 21 fails when the members are not self-adjoint for
the form (`clifford_not_conj_neg_needs_selfAdjoint`). The conclusions of statements 25 and 26 fail
for four anticommuting matrices with squares +1, +1, +1, +1, for which i·D(2, −2, 0) lies in the
span of the six products (`torus_lorentz_dilation_needs_signature`,
`torus_lorentz_needs_signature`). Both signs in statement 25 occur, for Clifford sets of one form
(`torus_lorentz_dilation_both_signs`). Statements 28 and 30 fail for g = 0
(`exists_aligned_needs_hg`, `exists_clifford_map_iff_needs_hg`). Four theorems named
`_hyps_inhabited` give data satisfying the hypotheses of statements 25, 26 and 27 with δ ≠ 0 or x ≠
0, and the two conditions of statements 23 and 24. The other theorems are the forms with hypotheses
deleted or conclusions sharpened from which `Solution.lean` derives statements 15, 16, 20, 22, 24,
28, 29 and 31, and helper lemmas. No control was written for the membership hypotheses of statement
19, for the Clifford hypothesis of statements 15 and 16, for statement 27 with other signs of the
squares, or for the hypothesis `h₁` of statement 31 (the control is written for `h₀`); in
statements 20, 21 and 22 the Clifford hypothesis was deleted as a whole, not half by half.

## 3. Prior work and credits

* **The scalar commutant (statement 6)** is Pauli's lemma: a 4 × 4 matrix commuting with the four
  Dirac matrices is a multiple of the unit matrix (Pauli 1936, Lemme 7). Pauli's four matrices have
  squares +1; replacing E₃ by iE₃ passes between the two conventions. In modern form it is the
  uniqueness of the intertwiner in the fundamental theorem on the Dirac algebra (Sanders 2010,
  Theorem 2.2).
* **Uniqueness of the form (statement 7).** For an irreducible representation of the complex
  Clifford algebra of an even-dimensional real quadratic space, the nondegenerate Hermitian form
  for which the vectors act as self-adjoint operators is unique up to a nonzero real factor
  (Besnard and Bizi 2018, Proposition 7, for the canonical real structure; they call their
  existence construction "essentially in" Robinson 1988 and leave the uniqueness proof to the
  reader; the abstract of Robinson 1988 states the uniqueness up to real multiples). Pauli's route
  (1936, equation (10) and the lines after it) is the one used here: the scalar commutant, then
  reality from the Hermitian conditions. For generators with squares +1, −1, −1, −1 this form is
  the Dirac adjoint (Sanders 2010, Theorem 3.5 and its proof, where a positivity condition makes
  the factor positive).
* **Zero or nondegenerate (statement 5)** is the irreducibility of the four matrices on ℂ⁴ applied
  to the kernel of G. It was not found stated separately.
* **The compatible forms (statements 1 and 2)** are the case E = ℂ⁴, with fixed algebra F = ℝ × ℝ ×
  ℂ, of the description of the Hermitian forms compatible with an étale algebra with involution (E,
  σ) as the scaled trace forms T_a(x, y) = Tr(a · x · σ(y)), a ∈ F (Bayer-Fluckiger, Lee and
  Parimala 2018, Section 1.2 and the proof of Proposition 1.4.1, for nondegenerate forms; Prasad
  and Rapinchuk 2010, Proposition 7.1 and the first paragraph of its proof, for symmetric bilinear
  forms, degenerate ones included). In matrix terms, statements 1 and 2 for invertible Hermitian G
  and the signature rule are the diagonalizable case of the canonical form of a matrix that is
  self-adjoint for an indefinite Hermitian form, where a sign ±1 is attached to each real
  eigenvalue (the sign characteristic; see Theorem 1.1 of Groenewald et al., arXiv:2007.13396,
  which refers to Gohberg, Lancaster and Rodman, Indefinite Linear Algebra and Applications, 2005,
  Chapter 5; the book was not opened).
* **The signature.** Over ℝ the form T_a, for invertible a, has signature (ρ + r_a, ρ + s_a), with
  ρ the number of pairs of factors exchanged by the involution and r_a, s_a the numbers of positive
  and negative coefficients of a at the other factors (Bayer-Fluckiger, Lee and Parimala 2018,
  Proposition 3.4.2 and its proof; the law is in the proof). For a quartic field with two real
  places and one complex place, ρ = 1: for invertible a the form is (2, 2) when the twist has
  opposite signs at the real places and (3, 1) or (1, 3) when it has equal signs.
* **Clifford set and neutral form.** A nondegenerate Hermitian form with an operator U whose
  adjoint U^× for the form satisfies U^×U = −1 is neutral (Besnard and Bizi 2018, Lemma 3); this is
  the idea of the "only if" halves of statements 3 and 4 for nondegenerate forms; the Lean proofs
  use an explicit vector in place of Sylvester's law and treat the degenerate forms separately. The
  form of an irreducible spinor module is neutral when the quadratic form is not positive definite
  (their Proposition 8; Trautman 2006 states the same without proof). With Sylvester's law of
  inertia: a nondegenerate Hermitian form on ℂ⁴ has a Clifford set exactly when its signature is
  (2, 2).
* **The traces, the basis, the conjugacy theorem (statements 13, 12, 14)** are stated in Pauli 1936
  for four anticommuting matrices with squares +1: Lemme 3 (the sum of the diagonal elements of the
  sixteen products γ^A vanishes, with an exception; the end of the sentence was not recovered from
  the scan), Lemme 4 (the γ^A are linearly independent, and an arbitrary 4 × 4 matrix is a
  combination of them) and the "Théorème fondamental" (for two sets γ^μ and γ′^μ there is a
  nonsingular S with γ′^μ = Sγ^μS⁻¹). Replacing E₃ by iE₃ passes to the squares used here. For
  squares +1, −1, −1, −1 the conjugacy is in Sanders 2010, Theorem 2.2. Shirokov 2018 states the
  conjugacy theorem as Theorem 27, "(Pauli)", and the orthonormality of the basis for Tr(U†V) as
  Theorems 14–15; see also Arminjon and Reifler 2008, Appendix A, Theorems 1 and 3.
* **The unitary Lie algebra and the ten (statements 15, 16, 19)** are stated in Shirokov 2018,
  Section 5.4, Table 6. Row 6: the group of the U in the complexified Clifford algebra of a space
  of dimension n = p + q with U‡U = e, where ‡ is reversion with complex conjugation, has as Lie
  algebra the grades congruent to 2 and 3 modulo 4 together with i times the grades congruent to 0
  and 1; its dimension is 2ⁿ, and for n even and q ≠ 0 the group is isomorphic to U(2^((n−2)/2),
  2^((n−2)/2)). For n = 4 this is 6 + 4 and i · (1 + 4 + 1), statement 15 in the convention used
  here. Row 14: the Lie algebra of the real group is the grades 2 and 3, the ten. The table gives
  no proof and refers to Snygg 1997 and to Shirokov, arXiv:1704.03713 (neither was opened); the
  commutation relations by grade are eq. (5) of Shirokov, arXiv:1409.2452. Todorov 2011,
  Proposition 2.2, states that the pseudo-antihermitian elements span the 16-dimensional Lie
  algebra u(2, 2) and that sp(4, ℝ) is spanned by the γ_μν and the odd elements γ_μ, and leaves the
  proof to the reader; his generators are skew for the form and correspond to the products of three
  used here (a hand check made for this entry). Kastrup 2008, Section 5.1, says that the 15
  generators of SU(2, 2) "can be expressed by the four Dirac matrices … and their eleven
  independent products". Steinacker and Tran (arXiv:2312.16110, eqs. (2.4a), (3.4)–(3.5)) write
  generators Σ_μν, Σ_μ4, Σ_μ5 and Σ_45 = ½γ₀γ₁γ₂γ₃ that "satisfy the su(2, 2) algebra" and call the
  generator with indices 45 "(the dilation)"; it is the one place read that gives the fourfold
  product this name.
* **The action of the six (statements 17, 18)** is in Sanders 2010, Proposition 2.6, for squares
  +1, −1, −1, −1: S g_b S⁻¹ = g_a Λ^a_b, and the inverse of the derivative of S ↦ Λ is λ ↦ ¼ λ^b_a
  g_b g^a, which is checked in his proof. The proposition refers to Lawson and Michelsohn, Theorem
  2.10 (not opened).
* **Clifford sets of one form (statements 20, 21, 22).** A special case of statements 20 and 22 is
  Sanders 2010, Theorem 3.5: for Hermitian matrices A, A′ with π(g_a)ᴴ = A π(g_a) A⁻¹, a positivity
  condition An > 0 and a charge conjugation, there is an L in GL(4, ℂ), unique up to a sign, with
  Lᴴ A′ L = A and π = L⁻¹π′L. With A′ = A this is an intertwiner preserving the form for two
  Clifford sets in one positivity class; the second alternative of statement 20 is excluded there
  by hypothesis. Statement 21 is in the remark after that proof, γ₅ᴴ A₀ γ₅ = −A₀, where γ₅ sends
  each g_a to its negative (his Lemma 2.1), with the uniqueness of his Theorem 2.2; compare
  Arminjon and Reifler 2008, Theorem 5 ("The matrix Aγ⁰ is either positive definite or negative
  definite"), and Besnard and Bizi 2018, Section 2.8, where a form is "determined up to a sign".
  Statement 22 is the uniqueness of the intertwiner up to a nonzero complex factor (Sanders,
  Theorem 2.2) applied to a matrix preserving the form. Not found stated: that the Clifford sets of
  one form make two classes under its unitary group, exchanged by E ↦ −E, or a conjugacy theorem
  with an intertwiner preserving the form and no positivity condition. Searched: the whole text of
  Besnard–Bizi (time-orient, up to a sign, unitary, orbit, Pauli), Shirokov 2018 and Shirokov,
  arXiv:1409.2449 (unitar), and two web queries.
* **Two forms (statements 23, 24).** For nonsingular forms one inclusion is a case of a canonical
  form (Mehl, Mehrmann and Xu 2000): Theorem 2.3 is the canonical form of a regular Hermitian
  pencil, which they trace to Weierstrass and Kronecker and prove by reference to Thompson 1976
  (not opened); Lemma 4.3 says that a matrix self-adjoint for two nonsingular Hermitian forms is
  block diagonal along the spectrum of the pencil; Theorem 4.4, types (1)–(3), gives its form. With
  four distinct eigenvalues, two real and one conjugate pair, the matrix is diag(λ₁, λ₂, λ, conj λ)
  (a reading of the case p = 1 made for this entry): when the two conditions hold, a matrix
  self-adjoint for both forms is a D(x). Their Remark 4.1(3), "A is H-self-adjoint if and only if
  iA is H-skew-adjoint", passes from statement 24 to statement 23. Not found there, nor by two web
  queries on the common isometries of two Hermitian forms: degenerate forms, which statements 23
  and 24 allow; the statement that the common skew operators are exactly the torus; and the
  converse.
* **The torus against the six and the fourfold product (statements 25 to 29 and 31)** were not
  found stated. Three ingredients are in print. The classification: Sugiura 1959, Section 3, type A
  III (ending on p. 401), where a real form of index m has m + 1 conjugacy classes of Cartan
  subalgebras, told apart by the dimension of the vector part; and del Olmo, Rodríguez and
  Winternitz 1996, Table 1, with twelve classes of maximal abelian subalgebras of su(2, 2), three
  of them Cartan, among them M2, "Cartan noncompact, OD (1, 0) + (0, 1) + (1, 1)", which is the
  type of the torus here when g₀g₁ < 0 (a reading made for this entry). Neither places a Cartan
  subalgebra against the Lorentz algebra and the dilation. The combination: Braun, Korchemsky and
  Müller 2003, eq. (16), "L₀ = (i/2)(D + M₋₊), E = (i/2)(D − M₋₊)", where E "counts the twist"; no
  Cartan subalgebra appears there. The square: Todorov 2011, eqs. (2.13)–(2.14), where every even
  element is z⁰ + z^j γ_0j with z = x + ωy and ω² = −1, and "spin(3, 1) … is nothing but sl(2, ℂ)";
  hence a combination of the six squares to a real number plus a real multiple of ω: the shape of
  the last clause of statement 25, whose two coefficients δ² − t² and 2δt are determined here.
  Searched without a hit: three arXiv API queries ("Cartan subalgebras" with "conformal algebra";
  "maximal abelian subalgebras" with "su(2,2)"; "modular Hamiltonian" with "null plane", dilation
  and boost), three web queries, and whole-file term counts (lorentz, dilat, boost, spinor and
  others) in Sugiura, in del Olmo–Rodríguez–Winternitz and in Thomova–Winternitz,
  arXiv:physics/9707005.
* **The Clifford map (statement 30)** is statement 4 restated by polarization: a linear γ with
  γ(x)² = q(x) · 1 is a Clifford set on a q-orthogonal basis. No separate search was made.
* **Not found.** Statements 4 and 8, which state the criterion in terms of the two real entries of
  a twisted trace form, and the instances 9 and 10 were searched for (web and arXiv queries on
  2026-12-22, and full-text searches of Bayer-Fluckiger–Lee–Parimala and Prasad–Rapinchuk for
  "Clifford", "anticommut", "Dirac" and "gamma matri") and not found. The "if" half of statement 3
  is an explicit matrix and is this work's. Statements 4 and 8 are the composition of the two
  preceding items; whether the composition is new is not known beyond that search. For statements
  12 to 31 the searches were made on 2026-12-24 and are named in the items above. Not found stated:
  the two classes under the unitary group of the form (statements 20 to 22 as a whole); "exactly
  the torus" for two forms, with its converse (statements 23 and 24); and statements 25 to 29 and
  31. Whether these statements are new is not known beyond that search.
* **What is not formalized.** The statements are about spans of matrices. That the six, the ten and
  the fifteen are isomorphic as Lie algebras to so(3, 1), to sp(4, ℝ) ≅ so(3, 2) and to su(2, 2) ≅
  so(4, 2) is not formalized; nor is the signature of a form, nor that the map of statements 17 and
  18 respects commutators (which follows from the Jacobi identity), nor that the six are closed
  under the commutator. No theorem of the library states that closure, which the reading of the
  six as a Lie algebra needs beside statements 17 and 18; it follows from statements 6, 13, 17 and
  18 with the Jacobi identity, and the closure of the six together with the four products of three
  is statement 19. The general theorems of the sources, for arbitrary dimension or an arbitrary
  étale algebra, are not formalized either.
* **Read levels.** In Besnard–Bizi, Sanders, Bayer-Fluckiger–Lee–Parimala and Prasad–Rapinchuk
  (arXiv versions) and in Trautman (author's posted copy) the cited statements, and their proofs
  where the source gives one, were read in the full texts; the papers were not read from beginning
  to end. The full-text term searches are the two named in the "Not found" item. Of Groenewald et
  al., Theorem 1.1 was read (arXiv v1). Pauli 1936 was read only as text snippets returned by a
  full-text search of the scanned reprint in his Collected Scientific Papers: no page image and no
  continuous page was seen, the statements of Lemmes 3, 4 and 7 and of the Théorème fondamental
  were assembled from snippets with the symbols restored by hand, the pages of the lemmas were not
  determined, and the 1936 printing was not opened. Of Robinson 1988 only the abstract was read.
  For statements 12 to 31 no source was read in full; each was read at the cited passage only:
  Sanders (arXiv v2), Besnard–Bizi, Section 2.8 (arXiv v3), Todorov, Section 2 (arXiv v2), Shirokov
  2018, Sections 3.4, 4.2 and 5.4 (arXiv v2), with pages 1–3 of arXiv:1409.2452, Arminjon–Reifler,
  Appendix A (arXiv v3), Kastrup, Section 5.1, Steinacker–Tran, Sections 2 to 3.1 (arXiv v1),
  Mehl–Mehrmann–Xu, Sections 2 to 4.1 (authors' posted copy; its numbering was not compared with
  the journal's), Sugiura, Section 3, type A (text of the journal scan), del
  Olmo–Rodríguez–Winternitz, Section 2 and Table 1, and Braun–Korchemsky–Müller, Section 2.1 (arXiv
  versions). The DOIs of Shirokov 2018 and of Mehl–Mehrmann–Xu 2000 were checked against Crossref.
  Not opened, among the works these sources cite: Good 1955, Lawson–Michelsohn, Snygg 1997,
  Thompson 1976, Lancaster–Rodman 2005, Brooksbank–Wilson 2012, Patera–Winternitz–Zassenhaus
  1975–77. Also not opened: Dirac 1936, Mack–Salam 1969, Barut–Rączka, Penrose–Rindler and
  Shirokov, arXiv:1704.03713 (for statements 15, 16 and 19); Robinson 1988 beyond its abstract,
  Varlamov and Dimock 1982 (for statements 20 to 22); Gohberg–Lancaster–Rodman and Thompson 1991
  (for statements 23 and 24); del Olmo et al. 1990, Kostant, Hislop–Longo and Casini–Huerta–Myers
  (for statements 25 to 29 and 31). Messiah and Jauch–Rohrlich were not re-opened, and their
  statements of the basis and the traces (statements 12 and 13) were not seen.
* **Other formalizations.** The proofs use Mathlib's matrices and complex numbers, not its
  `CliffordAlgebra`. A case-insensitive search of every `.lean` file of the pinned Mathlib found no
  Dirac, gamma or Pauli matrices ("dirac" occurs only for the Dirac measure and delta, "pauli" only
  inside an author's name). Physlib (formerly PhysLean) defines the four Dirac matrices as 4 × 4
  complex matrices and proves their anticommutation relations, the linear independence over ℝ of
  their sixteen ordered products, the isomorphism of the real algebra they generate with Mathlib's
  Clifford algebra, the relation (γ^μ)ᴴ = γ⁰γ^μγ⁰ for its chiral matrices, and that 4 is the least
  size of matrices satisfying the relations; a search of its files at the earlier of the two
  commits named in `formalization.yaml` found no statement that the commutant is scalar and none on
  the uniqueness of the Hermitian form. The registry entry PALOMAR-2026-08-27-000017 (SpinorLean)
  develops spinor modules by exterior and matrix models; a search of every file of its registered
  commit found no Hermitian or sesquilinear form (it has a bilinear pairing on the exterior model).
* **Other formalizations, statements 12 to 31** (searched on 2026-12-24). In the pinned Mathlib
  (9,123 `.lean` files, case-insensitive fixed strings) no file contains gamma matri, gammaMat,
  diracMat, PauliMatri, su(2,2), U(2,2), conformal algebra, so(3,1), so(1,3), Lorentz,
  pseudo-unitary or pencil. It has `LieAlgebra.Orthogonal.so'` and
  `skewAdjointMatricesLieSubalgebra J`, both for the bilinear condition Aᵀ J = −J A,
  `Matrix.unitaryGroup` for the definite form, and `LieSubalgebra.IsCartanSubalgebra` in general;
  no line has `LieSubalgebra` together with unitary, conjTranspose or ᴴ, so the Lie algebra of the
  unitary group of a Hermitian form is not there. In Physlib at the later commit named in
  `formalization.yaml` (1,964 `.lean` files) ten files were read by declaration list; the tree as a
  whole was searched by path names only and was not cloned. Found: `trace_star_γProd_mul_γProd` and
  `linearIndependent_γProd` (the sixteen ordered products of its explicit Dirac matrices are
  trace-orthogonal and independent over ℝ); `Fermion.Dirac.IsCliffordFamily` (any size, squares +1,
  −1, −1, −1; the name used here, in another namespace) with `isLeast_size_isCliffordFamily`; and
  `lorentzAlgebra` (real 4 × 4 matrices with Aᵀη = −ηA) with its basis and brackets. Not in the
  files read: the conjugacy of two families, a basis over ℂ for an arbitrary family, the commutator
  action onto `lorentzAlgebra`, su(2, 2), a torus. Between the two commits 113 files changed, none
  under `Relativity/CliffordAlgebra`, `Fermions/Dirac` or `LorentzAlgebra`. The registry's public
  data (revision 4238, 4,291 results) was queried by titles and abstracts, not by repositories, for
  clifford, dirac, gamma matrices, pauli, su(2,2), conformal algebra, cartan subalgebra, hermitian
  pencil, pencil, lorentz, spinor and unitary group. The nearest entries by others are
  PALOMAR-2026-08-27-000017 (spinor modules; kernel and image of the map from spin to isometries)
  and PALOMAR-2026-10-05-000007 (Markman; Clifford algebras, spin representations); by the same
  author as this entry, PALOMAR-2026-11-14-000019 (invariant forms on so(3, 1)) and
  PALOMAR-2026-11-12-000002 (conformal Killing fields). No entry was found on Pauli's theorem, the
  sixteen-product basis, su(2, 2) in matrices, Cartan subalgebras or pairs of Hermitian forms.

## 4. Layout

* `Challenge.lean`: the thirty-one compared statements and the definitions they use; imports
  Mathlib only.
* `Solution.lean`: the same statements, proved.
* `TwistedClifford/Defs.lean`: the definitions, byte-identical with the block in `Challenge.lean`
  (`scripts/check_defs.sh`).
* `TwistedClifford/Torus.lean`: statements 1 and 2.
* `TwistedClifford/Existence.lean`, `TwistedClifford/NonExistence.lean`,
  `TwistedClifford/Quartic.lean`, `TwistedClifford/Main.lean`: statements 3, 4 and 8 with every
  hypothesis, statement 9 for an arbitrary nonzero complex entry, and statement 10.
* `TwistedClifford/Unique.lean`: the scalar commutant and the uniqueness of the form.
* `TwistedClifford/Controls.lean`: statement 5, the forms of statements 1 to 11 with the weakened
  hypotheses that are compared, the roots of the quartic, and the controls for statements 1 to 11.
* `TwistedClifford/Basis.lean`: statements 12, 13 and 14.
* `TwistedClifford/UnitaryAlgebra.lean`: statements 15 and 16 (with a Hermitian hypothesis that is
  not used), 17 and 18.
* `TwistedClifford/Conjugacy.lean`: statements 19 and 21, and statements 20 and 22 with fuller
  hypotheses.
* `TwistedClifford/TorusLorentz.lean`: statements 25, 26 and 27, and the existence half of
  statement 28.
* `TwistedClifford/FormsMeet.lean`: statement 23, and statement 24 in the direction from the two
  conditions.
* `TwistedClifford/CliffordMap.lean`: statement 30.
* `TwistedClifford/Extension.lean`: imports the six files above.
* `TwistedClifford/ControlsExt.lean`: the forms of statements 15, 16, 20, 22, 24, 28, 29 and 31
  that are compared, and the controls for statements 12 to 31.
* `Axioms.lean`: the axiom audit (`lake env lean Axioms.lean`).
* `comparator.json`, `formalization.yaml`, `BUILD.txt`: the registry configuration, the metadata,
  and the build record with file hashes.

## 5. Build

Lean `v4.35.0-rc2`, Mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55` (`lean-toolchain`,
`lake-manifest.json`).

```
lake exe cache get
lake build
lake env lean Axioms.lean
```

`lake build` builds `TwistedClifford`, `Challenge` and `Solution`; the warnings are the thirty-one
placeholders of `Challenge.lean`. `lake env lean Axioms.lean` prints 481 lines, the 31 compared
statements and 450 library theorems: 477 depend on `propext`, `Classical.choice` and `Quot.sound`,
2 on `propext` only, and 2 on no axioms. The compared statements depend on the axioms `propext`,
`Classical.choice` and `Quot.sound` only. A local run of the registry's Comparator (with its
sandbox off; not the registry's own run) accepts the 31 names of `comparator.json`. `BUILD.txt`
records the build, the axioms and the Comparator run.

Two helper lemmas carry `set_option maxHeartbeats 4000000 in`: `trace_mul_cprod` in `Basis.lean`
(256 cases) and `ten_gen` in `Conjugacy.lean` (100 cases). The proof files for statements 12 to 31
switch off linters for the whole file: `linter.unusedSimpArgs`, `linter.unusedVariables`,
`linter.unreachableTactic` and `linter.unusedTactic` in `Basis.lean`, `UnitaryAlgebra.lean` and
`Conjugacy.lean`; `linter.unusedSimpArgs` and `linter.unusedVariables` in `TorusLorentz.lean`,
`FormsMeet.lean` and `CliffordMap.lean`; `linter.unusedSimpArgs`, `linter.unreachableTactic` and
`linter.unusedTactic` in `ControlsExt.lean`. `Existence.lean` switches off `linter.unusedSimpArgs`.

## 6. Scope: the author's physical reading

The author's framework, Pisot Dimensional Theory, reads Q, the real root greater than 1 of
x⁴ = x + 1, physically: multiplication by Q is its quartic tick, the trace form of the field ℚ(Q),
of signature (3, 1), is its spacetime metric, and the twist of the Hermitian trace form on the four
embeddings of ℚ(Q) is the tick Q itself. Q is positive at one real place and negative at the
other. On that reading statement 9 says that the tick-twisted form carries four Clifford generators
with the signs of the metric, statement 7 that it is the only Hermitian form, up to a real scale,
for which they are self-adjoint, and statement 10 that the untwisted form carries none. These are
identifications of the framework, the same kind of statement as "the metric tensor is spacetime
geometry".

## 7. Authorship, production and licence

Stephanie Alexander. The Lean was developed with AI assistance (Anthropic Claude, in Claude Code)
under the author's direction. The literature check was made in AI-assisted sessions and checked by
separate audit passes; the builds and a local run of the registry's Comparator were made on the
author's machine. `formalization.yaml` (`automation`, `review`) gives the account.

**Statements 12 to 31.** The statements were drafted by the main session from two exact
computations in the author's research notes, and checked in exact arithmetic and numerically before
any proof was written. A separate agent then audited the statements before the proving began, with
random checks of its own (8,000 combinations on statement 25); it found no statement false, and
changes to four statements and one change of name followed from its report. Two proving agents
wrote the proofs, each in its own copy of the package: statements 12 to 22 in six compile attempts,
statements 23 to 31 in five. A third agent tried to delete each hypothesis and wrote
`ControlsExt.lean`; it found no statement false or vacuous. The compared statements changed as a
result: the Hermitian hypothesis was deleted in statements 15 and 16; the Hermitian
and nonzero hypotheses were deleted in statement 20, to which the invertibility of U was added;
the self-adjointness part of the hypothesis was deleted in statement 22; statements 23 and 24 were
replaced by
their "if and only if" forms; statement 28 was made an equivalence and statement 29 added;
statement 31 was given both coefficients. The main session rebuilt the package after each stage,
with the results recorded in section 5 and in `BUILD.txt`.

**Revision.** The eleven-statement version of this repository (statements 1 to 11) was submitted to
the registry earlier. The registry's automated review passed the mechanical verification and asked
for more on one ground: the sign criterion "follows directly from two results identified in the
submission", and "A submission would need to compare a mathematically substantive extension or
application of the criterion." Statements 20 to 29 and 31 are the extension and application: the
classes of Clifford sets under the unitary group of the form (20 to 22), the matrices skew or
self-adjoint for two forms at once (23, 24), and the torus against the six and the fourfold
product, with the quartic as an instance (25 to 29, 31). Statements 12 to 19 are the facts,
stated in the literature (section 3) and proved here, on which they rest. Statement 30 is
statement 4 restated as a Clifford map.

Licence: MIT (`LICENSE`).

## References

* M. Arminjon, F. Reifler, Dirac equation: representation independence and tensor transformation,
  Braz. J. Phys. 38 (2008) 248–258, arXiv:0707.1829.
* E. Bayer-Fluckiger, T.-Y. Lee, R. Parimala, Embeddings of maximal tori in classical groups and
  explicit Brauer–Manin obstruction, J. Eur. Math. Soc. 20 (2018) 137–163, doi:10.4171/JEMS/762,
  arXiv:1410.5067.
* F. Besnard, N. Bizi, On the definition of spacetimes in noncommutative geometry: Part I, J. Geom.
  Phys. 123 (2018) 292–309, doi:10.1016/j.geomphys.2017.09.008, arXiv:1611.07830.
* V. M. Braun, G. P. Korchemsky, D. Müller, The uses of conformal symmetry in QCD, Prog. Part.
  Nucl. Phys. 51 (2003) 311–398, arXiv:hep-ph/0306057.
* M. A. del Olmo, M. A. Rodríguez, P. Winternitz, The conformal group SU(2,2) and integrable
  systems on a Lorentzian hyperboloid, Fortschr. Phys. 44 (1996) 199–233, arXiv:hep-th/9407080.
* G. J. Groenewald, D. B. Janse van Rensburg, A. C. M. Ran, F. Theron, M. van Straaten, mth roots
  of H-selfadjoint matrices, arXiv:2007.13396.
* H. A. Kastrup, On the advancements of conformal transformations and their associated symmetries
  in geometry and theoretical physics, Ann. Phys. (Berlin) 17 (2008) 631–690, arXiv:0808.2730.
* C. Mehl, V. Mehrmann, H. Xu, Canonical forms for doubly structured matrices and pencils,
  Electron. J. Linear Algebra 7 (2000) 112–151, doi:10.13001/1081-3810.1051.
* W. Pauli, Contributions mathématiques à la théorie des matrices de Dirac, Ann. Inst. H. Poincaré
  6 (1936), no. 2, 109–136; reprinted in his Collected Scientific Papers (ed. R. Kronig and V. F.
  Weisskopf), Interscience 1964, vol. 2, 753–780.
* G. Prasad, A. S. Rapinchuk, Local-global principles for embedding of fields with involution into
  simple algebras with involution, Comment. Math. Helv. 85 (2010) 583–645, doi:10.4171/CMH/206,
  arXiv:0806.0596.
* P. L. Robinson, Spinors and canonical hermitian forms, Glasgow Math. J. 30 (1988) 263–270,
  doi:10.1017/S0017089500007345.
* K. Sanders, The locally covariant Dirac field, Rev. Math. Phys. 22 (2010) 381–430,
  doi:10.1142/S0129055X10003990, arXiv:0911.1304.
* D. S. Shirokov, Clifford algebras and their applications to Lie groups and spinors, in:
  Proceedings of the Nineteenth International Conference on Geometry, Integrability and
  Quantization (Sofia: Avangard Prima, 2018), 11–53, doi:10.7546/giq-19-2018-11-53,
  arXiv:1709.06608.
* D. S. Shirokov, Symplectic, orthogonal and linear Lie groups in Clifford algebra, Adv. Appl.
  Clifford Algebras 25 (2015) 707–718, arXiv:1409.2452; and, by the same author, arXiv:1409.2449.
* H. C. Steinacker, T. Tran, Spinorial description for Lorentzian hs-IKKT, arXiv:2312.16110
  (preprint).
* M. Sugiura, Conjugate classes of Cartan subalgebras in real semisimple Lie algebras, J. Math.
  Soc. Japan 11 (1959) 374–434, doi:10.2969/jmsj/01140374.
* Thomova and Winternitz, arXiv:physics/9707005 (read by whole-file term search only).
* I. Todorov, Clifford algebras and spinors, Bulg. J. Phys. 38 (2011) 3–28, arXiv:1106.3197.
* A. Trautman, Clifford algebras and their representations, in: Encyclopedia of Mathematical
  Physics, vol. 1, Elsevier 2006, 518–530, doi:10.1016/B0-12-512666-2/00016-X.
