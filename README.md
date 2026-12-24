# Clifford sets for the twisted trace forms on ℂ⁴

A quartic number field K with two real places and one complex place embeds into ℂ⁴ by
a ↦ (σ₁a, σ₂a, σ₃a, conj σ₃a). Multiplication by a field element is then a diagonal matrix, and the
Hermitian forms compatible with these multiplications are the twisted trace forms
Tr(a · x · σ(y)), a ∈ K ⊗ ℝ = ℝ × ℝ × ℂ, where σ is complex conjugation on K ⊗ ℂ = ℂ⁴ (in these
coordinates it conjugates the entries and exchanges the last two). In coordinates such a form is

  twisted g₀ g₁ g = diag(g₀, g₁) ⊕ [[0, g], [conj g, 0]],  g₀, g₁ real, g complex.

A **Clifford set** for a matrix G is four matrices E₀, E₁, E₂, E₃, each self-adjoint for G
(Eᴴ G = G E), pairwise anticommuting, with squares +1, +1, +1, −1.

This repository proves, in Lean 4 with Mathlib:

* a twisted trace form with g ≠ 0 has a Clifford set **exactly when g₀g₁ < 0**, that is, when the
  twist has opposite signs at the two real places;
* a Clifford set **fixes a nonzero Hermitian form up to a real scale**: any other Hermitian form
  for which the same four matrices are self-adjoint is a real multiple of it;
* a matrix commuting with the four matrices is a scalar, and a form with a Clifford set is zero or
  nondegenerate;
* for the quartic x⁴ = x + 1, whose two real roots have opposite signs, the form twisted by the
  roots has a Clifford set, and the untwisted form `twisted 1 1 1` has none.

The entry is **source-based**. The scalar commutant and the uniqueness of the form are classical
facts about the Dirac matrices, and the description of the compatible forms is the case of fixed
algebra ℝ × ℝ × ℂ of a known result; they are proved here independently, with explicit 4 × 4
matrices. The criterion in terms of the two real entries, and the quartic instance, were not found
stated in the literature searched (section 3).

The criterion joins two results printed separately: the Hermitian forms compatible with a maximal
torus of a unitary group are scaled trace forms (Bayer-Fluckiger–Lee–Parimala, after
Prasad–Rapinchuk for symmetric bilinear forms), and the Hermitian form of a spinor module is
neutral in indefinite signature (Besnard–Bizi, Proposition 8, which they call implicit in Robinson
1988). For the torus of a quartic field with two real places it says which compatible forms
are spinor forms for a Clifford set of signature (3, 1).

## 1. The compared statements (namespace `TwistedClifford`)

No number field appears in the statements: they are about `Matrix (Fin 4) (Fin 4) ℂ` and the roots
of x⁴ = x + 1. `Challenge.lean` carries the definitions and imports Mathlib only.

* `D x`, for x = (x₁, x₂, z) in ℝ × ℝ × ℂ, is the diagonal matrix with entries x₁, x₂, z, conj z.
* `IsTwisted G` says that G vanishes off the entries (0,0), (1,1), (2,3), (3,2).
* `IsSelfAdjointFor G E` is `Eᴴ * G = G * E`.
* `IsCliffordFor G E` says that E is a Clifford set for G; `eta i` is the sign of the square of
  `E i`.

1. `torus_comm_iff`: (D x)ᴴ G = G (D x) for every x exactly when `IsTwisted G`. No hypothesis; G
   need not be Hermitian.
2. `isTwisted_iff_exists_twisted`: for Hermitian G, `IsTwisted G` exactly when
   G = `twisted g₀ g₁ g` for some real g₀, g₁ and complex g.
3. `exists_timelike_iff`: if g₀ ≠ 0 or g₁ ≠ 0, a matrix E, self-adjoint for `twisted g₀ g₁ g`,
   with E² = −1 exists exactly when g₀g₁ < 0. Here g may be 0.
4. `exists_clifford_iff`: if g ≠ 0, `twisted g₀ g₁ g` has a Clifford set exactly when g₀g₁ < 0.
5. `clifford_eq_zero_of_det_eq_zero`: a matrix G with a Clifford set and det G = 0 is 0. G need
   not be Hermitian.
6. `commutant_scalar`: a matrix commuting with four pairwise anticommuting 4 × 4 complex matrices
   with squares +1, +1, +1, −1 is a scalar matrix. No form is involved.
7. `form_unique`: if E is a Clifford set for a nonzero Hermitian G, and each E i is self-adjoint
   for a Hermitian G′, then G′ = cG for a real c.
8. `torus_clifford_iff`: a nonzero Hermitian G satisfies (D x)ᴴ G = G (D x) for every x and has a
   Clifford set exactly when G = `twisted g₀ g₁ g` with g ≠ 0 and g₀g₁ < 0.
9. `quartic_tick_clifford`: for two distinct real roots r₀, r₁ of x⁴ = x + 1 and any complex root
   z, `twisted r₀ r₁ z` has a Clifford set.
10. `not_clifford_untwisted`: `twisted 1 1 1` has no Clifford set.
11. `exists_quartic_roots`: non-vacuity for statement 9; x⁴ = x + 1 has two distinct real roots
    and a complex root with nonzero imaginary part.

For G = 0 every matrix is self-adjoint, so the zero matrix has a Clifford set; that is why
statements 7 and 8 assume G ≠ 0 and statement 5 concludes G = 0.

## 2. The proofs

**Statements 1 and 2.** Entry by entry: (D x)ᴴ G = G (D x) says (conj dᵢ − dⱼ) Gᵢⱼ = 0 for the
diagonal entries d of D x, and conj dᵢ = dⱼ for every x exactly at the four positions of the
pattern. One generic x suffices (`torus_comm_iff_single`, not compared). For Hermitian G the two
surviving diagonal entries are real and G₃₂ = conj G₂₃, which is statement 2
(`isTwisted_iff_exists_twisted_aux`).

**Existence (statements 3, 4, 9).** For `twisted 1 (−1) 1` there is an explicit Clifford set with
entries in ℚ(i) (`canE`, `canE_clifford`), checked by matrix computation. If Sᴴ G S = G′ with S
invertible, then E ↦ S E S⁻¹ carries a Clifford set for G′ to one for G (`clifford_conj`). For
g₀ > 0 > g₁ and g ≠ 0 the diagonal matrix S = diag(1/√g₀, 1/√(−g₁), 1, 1/g) satisfies
Sᴴ · `twisted g₀ g₁ g` · S = `twisted 1 (−1) 1` (`scaleMat`, `scaleMat_congr`); for g₀ < 0 < g₁
the permutation matrix exchanging the two real coordinates reduces to that case (`swapMat`,
`exists_clifford_of_neg_pos`). For statement 3 the explicit matrix
E = [[0, b], [c, 0]] ⊕ diag(i, −i), with b = √(−g₀g₁)/g₀ and c = √(−g₀g₁)/g₁, is given
(`timelikeMat`, `exists_timelike_of_mul_neg`); it needs no hypothesis on g.

**Non-existence (statements 3, 4, 10).** If E is self-adjoint for G and E² = −1, then
Eᴴ G E = −G, so the form takes opposite values at u and Eu. When g₀, g₁ > 0 there is a vector u in
the span of the two real coordinates, with positive value, for which Eu satisfies
(Eu)₂ = g · (Eu)₃ (coordinates numbered 0 to 3, as for the entries of G); on such vectors the form
is nonnegative, a contradiction. The case g₀, g₁ < 0
follows by replacing G with −G. In statement 3, when one of g₀, g₁ is zero, the same argument is
run with a vector u whose coordinate at the zero entry vanishes and which satisfies u₂ = g · u₃
(`no_timelike_zero_pos`, `no_timelike_zero_left`, `no_timelike_zero_right`). In statement 4, when
g₀ or g₁ is zero the form is nonzero with determinant 0, so it has no Clifford set by statement 5
(`exists_clifford_iff_of_g`). For statements 4 and 10 the operator E is the generator E₃.

**The scalar commutant (statement 6).** Put A = E₀, K = E₂E₃, B = E₁ and L = i·E₁E₂. Then A and K
are commuting involutions, B anticommutes with A and commutes with K, and L commutes with A and
anticommutes with K. An eigenvector of X is refined to a joint eigenvector w of A and K in the same
eigenspace of X (`refine_eig`); the vectors w, Bw, Lw, BLw are eigenvectors of A + 2K with four
distinct eigenvalues, hence a basis of ℂ⁴, and X acts on each by the same scalar (`scalar_of_four`,
`commutant_scalar_aux`).

**Zero or nondegenerate (statement 5).** The kernel of G is stable under every operator that is
self-adjoint for G. The argument of statement 6, run inside the kernel, shows that a nonzero
kernel contains a basis.

**Uniqueness (statement 7).** By statement 5, G is invertible. Then G⁻¹G′ commutes with every
E i, so it is a scalar c by statement 6, and c is real because G and G′ are Hermitian.

**The joined statement (8)** is statements 1, 2, 4 and 5 together.

**The quartic (statements 9, 11).** For distinct real roots, (r₀ + r₁)(r₀² + r₁²) = 1, so
r₀ + r₁ > 0; a nonnegative root is greater than 1, so two nonnegative roots would make the left
side greater than 1; hence r₀r₁ < 0 (`quartic_roots_mul_neg`). A complex root is nonzero. The real
roots exist by the intermediate value theorem; a non-real root is a root of
x² + (r₀ + r₁)x + (r₀ + r₁)² − r₀r₁, the quadratic factor complementary to the two real roots,
whose discriminant 4r₀r₁ − 3(r₀ + r₁)² is negative (`quartic_nonreal_root`).

**Controls (not compared, `TwistedClifford/Controls.lean`).** Statement 2 fails without the
Hermitian hypothesis (`isTwisted_iff_exists_twisted_needs_hG`); statement 6 fails when any one of
the four commutation hypotheses is dropped (`commutant_scalar_needs_each`); statement 4 fails for
g = 0 (`exists_clifford_iff_needs_hg`); statement 3 fails for g₀ = g₁ = 0
(`exists_timelike_iff_needs_a_real_place`); statement 7 fails for G = 0 and without either
Hermitian hypothesis (`form_unique_needs_det`, `form_unique_needs_hG`, `form_unique_needs_hG'`);
statement 8 fails for G = 0 and without the Hermitian hypothesis (`torus_clifford_iff_needs_hdet`,
`torus_clifford_iff_needs_hG`).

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
* **The compatible forms (statements 1 and 2)** are the case E = ℂ⁴, with fixed algebra
  F = ℝ × ℝ × ℂ, of the description of the Hermitian forms compatible with an étale algebra with
  involution (E, σ) as the scaled trace forms T_a(x, y) = Tr(a · x · σ(y)), a ∈ F (Bayer-Fluckiger,
  Lee and Parimala 2018, Section 1.2 and the proof of Proposition 1.4.1, for nondegenerate forms;
  Prasad and Rapinchuk 2010, Proposition 7.1 and the first paragraph of its proof, for symmetric
  bilinear forms, degenerate ones included). In matrix terms, statements 1 and 2 for invertible
  Hermitian G and the signature rule are the diagonalizable case of the canonical form of a matrix
  that is self-adjoint for an indefinite Hermitian form, where a sign ±1 is attached to each real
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
  adjoint U^× for the form satisfies U^×U = −1 is neutral (Besnard and Bizi 2018, Lemma 3); this
  is the idea of the "only if" halves of statements 3 and 4 for nondegenerate forms; the Lean
  proofs use an explicit vector in place of Sylvester's law and treat the degenerate forms
  separately. The form of an irreducible spinor module is neutral when the quadratic form is not
  positive definite (their Proposition 8; Trautman 2006 states the same without proof). With
  Sylvester's law of inertia: a nondegenerate Hermitian form on ℂ⁴ has a Clifford set exactly when
  its signature is (2, 2).
* **Not found.** Statements 4 and 8, which state the criterion in terms of the two real entries of
  a twisted trace form, and the instances 9 and 10 were searched for (web and arXiv queries on
  2026-12-22, and full-text searches of Bayer-Fluckiger–Lee–Parimala and Prasad–Rapinchuk for
  "Clifford", "anticommut", "Dirac" and "gamma matri") and not found. The "if" half of statement
  3 is an explicit matrix and is this work's. Statements 4 and 8 are the composition of the two
  preceding items; whether the composition is new is not known beyond that search.
* **What is not claimed.** The four matrices of a Clifford set and their six commutators span a
  ten-dimensional real Lie algebra isomorphic to so(3, 2). For a nonzero Hermitian G with a
  Clifford set, the special unitary algebra of G, su(2, 2) ≅ so(4, 2), of dimension fifteen, is
  the real span of iEᵢ, EᵢEⱼ, EᵢEⱼEₖ and iE₀E₁E₂E₃ (distinct indices); the Eᵢ themselves are
  self-adjoint for G and are not in it. No statement about these Lie algebras is formalized here.
* **Read levels.** In Besnard–Bizi, Sanders, Bayer-Fluckiger–Lee–Parimala and Prasad–Rapinchuk
  (arXiv versions) and in Trautman (author's posted copy) the cited statements, and their
  proofs where the source gives one, were read in the full texts; the papers were not read from
  beginning to end. The full-text term searches are the two named in the "Not found" item. Of
  Groenewald et al., Theorem 1.1 was read (arXiv v1). Pauli 1936 was read only as text snippets
  returned by a full-text search of the scanned reprint in his Collected Scientific Papers: no
  page image and no continuous page was seen, the statement of Lemme 7 was assembled from
  overlapping snippets, and its page was not determined. Of Robinson 1988 only the abstract was
  read.
* **Other formalizations.** The proofs use Mathlib's matrices and complex numbers, not its
  `CliffordAlgebra`. A case-insensitive search of every `.lean` file of the pinned Mathlib found no
  Dirac, gamma or Pauli matrices ("dirac" occurs only for the Dirac measure and delta, "pauli" only
  inside an author's name). Physlib (formerly PhysLean) defines the four Dirac matrices as 4 × 4
  complex matrices and proves their anticommutation relations, the linear independence over ℝ of
  their sixteen ordered products, the isomorphism of the real algebra they generate with Mathlib's
  Clifford algebra, the relation (γ^μ)ᴴ = γ⁰γ^μγ⁰ for its chiral matrices, and that 4 is the least
  size of matrices satisfying the relations; a search of its files at the commit named in
  `formalization.yaml` found no statement that the commutant is scalar and none on the uniqueness
  of the Hermitian form. The registry entry PALOMAR-2026-08-27-000017 (SpinorLean) develops spinor
  modules by exterior and matrix models; a search of every file of its registered commit found no
  Hermitian or sesquilinear form (it has a bilinear pairing on the exterior model).

## 4. Layout

* `Challenge.lean`: the eleven compared statements and the definitions they use; imports Mathlib
  only.
* `Solution.lean`: the same statements, proved.
* `TwistedClifford/Defs.lean`: the definitions, byte-identical with the block in `Challenge.lean`
  (`scripts/check_defs.sh`).
* `TwistedClifford/Torus.lean`: statements 1 and 2.
* `TwistedClifford/Existence.lean`, `TwistedClifford/NonExistence.lean`,
  `TwistedClifford/Quartic.lean`, `TwistedClifford/Main.lean`: statements 3, 4 and 8 with every
  hypothesis, statement 9 for an arbitrary nonzero complex entry, and statement 10.
* `TwistedClifford/Unique.lean`: the scalar commutant and the uniqueness of the form.
* `TwistedClifford/Controls.lean`: statement 5, the forms with the weakened hypotheses that are
  compared, the roots of the quartic, and the controls.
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

`lake build` builds `TwistedClifford`, `Challenge` and `Solution`; the warnings are the eleven
placeholders of `Challenge.lean`. The compared statements depend on the axioms `propext`,
`Classical.choice` and `Quot.sound` only. `BUILD.txt` records the build, the axioms and a local run
of the registry's Comparator.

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

Licence: MIT (`LICENSE`).

## References

* E. Bayer-Fluckiger, T.-Y. Lee, R. Parimala, Embeddings of maximal tori in classical groups and
  explicit Brauer–Manin obstruction, J. Eur. Math. Soc. 20 (2018) 137–163, doi:10.4171/JEMS/762,
  arXiv:1410.5067.
* F. Besnard, N. Bizi, On the definition of spacetimes in noncommutative geometry: Part I, J. Geom.
  Phys. 123 (2018) 292–309, doi:10.1016/j.geomphys.2017.09.008, arXiv:1611.07830.
* G. J. Groenewald, D. B. Janse van Rensburg, A. C. M. Ran, F. Theron, M. van Straaten, mth roots
  of H-selfadjoint matrices, arXiv:2007.13396.
* W. Pauli, Contributions mathématiques à la théorie des matrices de Dirac, Ann. Inst. H. Poincaré
  6 (1936) 109–136.
* G. Prasad, A. S. Rapinchuk, Local-global principles for embedding of fields with involution into
  simple algebras with involution, Comment. Math. Helv. 85 (2010) 583–645, doi:10.4171/CMH/206,
  arXiv:0806.0596.
* P. L. Robinson, Spinors and canonical hermitian forms, Glasgow Math. J. 30 (1988) 263–270,
  doi:10.1017/S0017089500007345.
* K. Sanders, The locally covariant Dirac field, Rev. Math. Phys. 22 (2010) 381–430,
  doi:10.1142/S0129055X10003990, arXiv:0911.1304.
* A. Trautman, Clifford algebras and their representations, in: Encyclopedia of Mathematical
  Physics, vol. 1, Elsevier 2006, 518–530, doi:10.1016/B0-12-512666-2/00016-X.
