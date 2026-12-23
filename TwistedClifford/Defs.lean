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

end

end TwistedClifford

-- END DEFINITIONS
