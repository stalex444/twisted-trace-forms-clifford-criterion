module

public import Mathlib

@[expose] public section

/-!
# Definitions of the compared statements

This block is carried byte-identically by `Challenge.lean` (`scripts/check_defs.sh` checks it).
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
