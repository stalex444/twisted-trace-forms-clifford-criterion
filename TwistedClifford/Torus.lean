module

public import TwistedClifford.Defs

@[expose] public section

/-!
# The torus commutant among Hermitian forms (n = 4)

Setting. A quartic number field with two real places and one complex place embeds
into `ℂ⁴` by `x ↦ (σ₁ x, σ₂ x, σ₃ x, σ̄₃ x)`.  Multiplication by `x` is the
diagonal matrix

  `D x = diagonal ![x.1, x.2.1, x.2.2, star x.2.2]`,   `x : ℝ × ℝ × ℂ`.

Main results (all over `ℂ`, `G : Matrix (Fin 4) (Fin 4) ℂ`):

* `skewI_iff` — for ANY square matrix `A`, `(I • A)ᴴ * G + G * (I • A) = 0 ↔ Aᴴ * G = G * A`
  (`I`-skewness of the compact torus is `G`-"normality" of the split torus).
* `diag_comm_iff` — for ANY diagonal `d`, `(diagonal d)ᴴ * G = G * diagonal d ↔
  ∀ i j, (star (d i) - d j) * G i j = 0` (entrywise reading).
* `torus_comm_iff_aux` — `(∀ x, (D x)ᴴ * G = G * D x) ↔ IsTwisted G`, where `IsTwisted G`
  says `G` is supported on the entries `(0,0), (1,1), (2,3), (3,2)` — the twisted trace form
  pattern `diag(g₀, g₁) ⊕ [[0, g], [star g, 0]]`.  No Hermitian hypothesis is needed.
* `torus_skewI_iff` (first form) — `(∀ x, (I • D x)ᴴ * G + G * (I • D x) = 0) ↔ IsTwisted G`.
* `torus_skew_eq_zero` — `(∀ x, (D x)ᴴ * G + G * D x = 0) → G = 0` (any `G`).
* `isTwisted_iff_exists_twisted_aux` (parametrisation) — for Hermitian `G`,
  `IsTwisted G ↔ ∃ g₀ g₁ : ℝ, ∃ g : ℂ, G = twisted g₀ g₁ g`, with `twisted_injective`;
  so the Hermitian solution space is the real 4-parameter family `(g₀, g₁, g) ∈ ℝ × ℝ × ℂ`.
* `det_block` / `det_block_re_neg` — for Hermitian `G` with `G 2 2 = G 3 3 = 0`, the complex
  2×2 block has `det = -(normSq (G 2 3))`, a real number, strictly negative when `G 2 3 ≠ 0`
  (the block is indefinite of signature (1,1)); `hermitian_diag_re` — the diagonal entries are real.
* `finrank_hermitianCommutant` (dimension) — the real vector space of Hermitian `G`
  commuting with the torus in the sense of `torus_comm_iff_aux` has `finrank ℝ = 4`.
-/

open Matrix Complex

namespace TwistedClifford

noncomputable section

@[simp] lemma dvec_zero (x : ℝ × ℝ × ℂ) : dvec x 0 = (x.1 : ℂ) := rfl
@[simp] lemma dvec_one (x : ℝ × ℝ × ℂ) : dvec x 1 = (x.2.1 : ℂ) := rfl
@[simp] lemma dvec_two (x : ℝ × ℝ × ℂ) : dvec x 2 = x.2.2 := rfl
@[simp] lemma dvec_three (x : ℝ × ℝ × ℂ) : dvec x 3 = star x.2.2 := rfl

/-! ### General lemmas (any index type) -/

section General
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `I`-skewness of `A` with respect to `G` is `G`-normality of `A`: `Aᴴ G = G A`. -/
theorem skewI_iff (A G : Matrix n n ℂ) :
    (I • A)ᴴ * G + G * (I • A) = 0 ↔ Aᴴ * G = G * A := by
  have hI : (star I : ℂ) = -I := by rw [Complex.star_def, Complex.conj_I]
  rw [conjTranspose_smul, hI, smul_mul_assoc, mul_smul_comm, neg_smul, neg_add_eq_sub,
    sub_eq_zero, smul_right_inj I_ne_zero, eq_comm]

/-- Entrywise reading of `(diagonal d)ᴴ G = G (diagonal d)`. -/
theorem diag_comm_iff (d : n → ℂ) (G : Matrix n n ℂ) :
    (diagonal d)ᴴ * G = G * diagonal d ↔ ∀ i j, (star (d i) - d j) * G i j = 0 := by
  rw [diagonal_conjTranspose]
  constructor
  · intro h i j
    have := congrFun (congrFun h i) j
    rw [diagonal_mul, mul_diagonal, Pi.star_apply] at this
    rw [sub_mul, this, mul_comm, sub_self]
  · intro h
    ext i j
    rw [diagonal_mul, mul_diagonal, Pi.star_apply]
    have := h i j
    rw [sub_mul, sub_eq_zero] at this
    rw [this, mul_comm]

end General

/-! ### The split torus is `G`-skew for no nonzero `G` -/

theorem D_one_one_one : D (1, 1, 1) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [D, dvec, Matrix.diagonal]

/-- If `(D x)ᴴ G + G D x = 0` for all `x`, then `G = 0` (evaluate at `x = (1,1,1)`). -/
theorem torus_skew_eq_zero (G : Matrix (Fin 4) (Fin 4) ℂ)
    (h : ∀ x, (D x)ᴴ * G + G * D x = 0) : G = 0 := by
  have h1 := h (1, 1, 1)
  rw [D_one_one_one, conjTranspose_one, one_mul, mul_one, ← two_smul ℂ G] at h1
  exact (smul_eq_zero.mp h1).resolve_left two_ne_zero

/-! ### The torus commutant is exactly the twisted pattern -/

theorem torus_comm_iff_aux (G : Matrix (Fin 4) (Fin 4) ℂ) :
    (∀ x, (D x)ᴴ * G = G * D x) ↔ IsTwisted G := by
  simp only [D, diag_comm_iff]
  constructor
  · intro h
    have hI : (star I : ℂ) = -I := by rw [Complex.star_def, Complex.conj_I]
    have hA : (-I - I : ℂ) ≠ 0 := by
      intro h0
      have := congrArg Complex.im h0
      norm_num at this
    have hB : (I - -I : ℂ) ≠ 0 := by
      intro h0
      have := congrArg Complex.im h0
      norm_num at this
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using h (1, 0, 0) 0 1
    · simpa using h (1, 0, 0) 0 2
    · simpa using h (1, 0, 0) 0 3
    · simpa using h (1, 0, 0) 1 0
    · simpa using h (0, 1, 0) 1 2
    · simpa using h (0, 1, 0) 1 3
    · simpa using h (1, 0, 0) 2 0
    · simpa using h (0, 1, 0) 2 1
    · have := h (0, 0, I) 2 2
      simp only [dvec_two, hI] at this
      exact (mul_eq_zero.mp this).resolve_left hA
    · simpa using h (1, 0, 0) 3 0
    · simpa using h (0, 1, 0) 3 1
    · have := h (0, 0, I) 3 3
      simp only [dvec_three, hI, star_neg, neg_neg] at this
      exact (mul_eq_zero.mp this).resolve_left hB
  · rintro ⟨h01, h02, h03, h10, h12, h13, h20, h21, h22, h30, h31, h33⟩ x i j
    fin_cases i <;> fin_cases j <;>
      simp [h01, h02, h03, h10, h12, h13, h20, h21, h22, h30, h31, h33, Complex.conj_ofReal]

/-- (first form) `I`-skewness for the whole torus is exactly the twisted pattern. -/
theorem torus_skewI_iff (G : Matrix (Fin 4) (Fin 4) ℂ) :
    (∀ x, (I • D x)ᴴ * G + G * (I • D x) = 0) ↔ IsTwisted G := by
  rw [← torus_comm_iff_aux]
  exact forall_congr' fun x => skewI_iff (D x) G

/-! ### Hermitian consequences: reality of the diagonal, the 2×2 block, parametrisation -/

theorem hermitian_entry {G : Matrix (Fin 4) (Fin 4) ℂ} (hG : Gᴴ = G) (i j : Fin 4) :
    star (G j i) = G i j := by
  have := congrFun (congrFun hG i) j
  rwa [conjTranspose_apply] at this

/-- The diagonal entries of a Hermitian matrix are real. -/
theorem hermitian_diag_re {G : Matrix (Fin 4) (Fin 4) ℂ} (hG : Gᴴ = G) (i : Fin 4) :
    ((G i i).re : ℂ) = G i i :=
  Complex.conj_eq_iff_re.mp (hermitian_entry hG i i)

theorem hermitian_diag_im {G : Matrix (Fin 4) (Fin 4) ℂ} (hG : Gᴴ = G) (i : Fin 4) :
    (G i i).im = 0 :=
  Complex.conj_eq_iff_im.mp (hermitian_entry hG i i)

/-- Determinant of the complex-place block `[[G 2 2, G 2 3], [G 3 2, G 3 3]]` of a Hermitian
`G` with vanishing `(2,2), (3,3)` entries: `-(normSq (G 2 3))`. -/
theorem det_block {G : Matrix (Fin 4) (Fin 4) ℂ} (hG : Gᴴ = G) (h22 : G 2 2 = 0)
    (h33 : G 3 3 = 0) :
    (G.submatrix ![2, 3] ![2, 3]).det = -(Complex.normSq (G 2 3) : ℂ) := by
  rw [Matrix.det_fin_two]
  simp only [submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    h22, h33, zero_mul, zero_sub, neg_inj]
  rw [← hermitian_entry hG 3 2]
  exact Complex.mul_conj (G 2 3)

/-- The block determinant is real and strictly negative when the twist `G 2 3 ≠ 0`:
the complex-place block is indefinite of signature `(1,1)`. -/
theorem det_block_re_neg {G : Matrix (Fin 4) (Fin 4) ℂ} (hG : Gᴴ = G) (h22 : G 2 2 = 0)
    (h33 : G 3 3 = 0) (hg : G 2 3 ≠ 0) :
    ((G.submatrix ![2, 3] ![2, 3]).det).re < 0 ∧ ((G.submatrix ![2, 3] ![2, 3]).det).im = 0 := by
  rw [det_block hG h22 h33]
  simp only [Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im, neg_zero,
    and_true, neg_lt_zero]
  exact Complex.normSq_pos.mpr hg

/-- Determinant of the abstract twist block `[[0, g], [star g, 0]]`. -/
theorem det_twistBlock (g : ℂ) : (!![0, g; star g, 0] : Matrix (Fin 2) (Fin 2) ℂ).det =
    -(Complex.normSq g : ℂ) := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, zero_mul, zero_sub, neg_inj]
  exact Complex.mul_conj g

theorem twisted_hermitian (g₀ g₁ : ℝ) (g : ℂ) : (twisted g₀ g₁ g)ᴴ = twisted g₀ g₁ g := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [twisted, conjTranspose_apply, Complex.conj_ofReal]

theorem twisted_isTwisted (g₀ g₁ : ℝ) (g : ℂ) : IsTwisted (twisted g₀ g₁ g) := by
  simp [IsTwisted, twisted]

@[simp] theorem twisted_apply_zero_zero (g₀ g₁ : ℝ) (g : ℂ) : twisted g₀ g₁ g 0 0 = g₀ := rfl
@[simp] theorem twisted_apply_one_one (g₀ g₁ : ℝ) (g : ℂ) : twisted g₀ g₁ g 1 1 = g₁ := rfl
@[simp] theorem twisted_apply_two_three (g₀ g₁ : ℝ) (g : ℂ) : twisted g₀ g₁ g 2 3 = g := rfl

/-- The twisted pattern with the Hermitian condition is exactly the 4-real-parameter family. -/
theorem isTwisted_iff_exists_twisted_aux {G : Matrix (Fin 4) (Fin 4) ℂ} (hG : Gᴴ = G) :
    IsTwisted G ↔ ∃ g₀ g₁ : ℝ, ∃ g : ℂ, G = twisted g₀ g₁ g := by
  constructor
  · rintro ⟨h01, h02, h03, h10, h12, h13, h20, h21, h22, h30, h31, h33⟩
    refine ⟨(G 0 0).re, (G 1 1).re, G 2 3, ?_⟩
    have h00 := hermitian_diag_re hG 0
    have h11 := hermitian_diag_re hG 1
    have h32 := hermitian_entry hG 3 2
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [twisted, h01, h02, h03, h10, h12, h13, h20, h21, h22, h30, h31, h33, h00, h11, h32]
  · rintro ⟨g₀, g₁, g, rfl⟩
    exact twisted_isTwisted g₀ g₁ g

theorem twisted_injective {g₀ g₁ g₀' g₁' : ℝ} {g g' : ℂ}
    (h : twisted g₀ g₁ g = twisted g₀' g₁' g') : g₀ = g₀' ∧ g₁ = g₁' ∧ g = g' := by
  refine ⟨?_, ?_, ?_⟩
  · have := congrFun (congrFun h 0) 0
    simpa using this
  · have := congrFun (congrFun h 1) 1
    simpa using this
  · have := congrFun (congrFun h 2) 3
    simpa using this

/-- For Hermitian `G`: the four conditions are equivalent. -/
theorem hermitian_T2 {G : Matrix (Fin 4) (Fin 4) ℂ} (hG : Gᴴ = G) :
    ((∀ x, (I • D x)ᴴ * G + G * (I • D x) = 0) ↔ (∀ x, (D x)ᴴ * G = G * D x)) ∧
    ((∀ x, (D x)ᴴ * G = G * D x) ↔ IsTwisted G) ∧
    (IsTwisted G ↔ ∃ g₀ g₁ : ℝ, ∃ g : ℂ, G = twisted g₀ g₁ g) :=
  ⟨forall_congr' fun x => skewI_iff (D x) G, torus_comm_iff_aux G, isTwisted_iff_exists_twisted_aux hG⟩

/-! ### The Hermitian commutant is a real 4-dimensional space -/

/-- The real vector space of Hermitian forms `G` with `(D x)ᴴ G = G (D x)` for all torus elements. -/
def hermitianCommutant : Submodule ℝ (Matrix (Fin 4) (Fin 4) ℂ) where
  carrier := {G | Gᴴ = G ∧ ∀ x, (D x)ᴴ * G = G * D x}
  add_mem' := by
    rintro A B ⟨hA, hA'⟩ ⟨hB, hB'⟩
    refine ⟨by rw [conjTranspose_add, hA, hB], fun x => ?_⟩
    rw [mul_add, add_mul, hA' x, hB' x]
  zero_mem' := ⟨conjTranspose_zero, fun x => by rw [mul_zero, zero_mul]⟩
  smul_mem' := by
    rintro c A ⟨hA, hA'⟩
    refine ⟨by rw [conjTranspose_smul, star_trivial, hA], fun x => ?_⟩
    rw [mul_smul_comm, smul_mul_assoc, hA' x]

theorem mem_hermitianCommutant {G : Matrix (Fin 4) (Fin 4) ℂ} :
    G ∈ hermitianCommutant ↔ Gᴴ = G ∧ ∀ x, (D x)ᴴ * G = G * D x := Iff.rfl

/-- The coordinates `(g₀, g₁, g)` of a Hermitian torus-commuting form. -/
def hermitianCommutantEquiv : hermitianCommutant ≃ₗ[ℝ] ℝ × ℝ × ℂ where
  toFun G := ((G.1 0 0).re, (G.1 1 1).re, G.1 2 3)
  map_add' A B := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
  map_smul' c A := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
  invFun p := ⟨twisted p.1 p.2.1 p.2.2, twisted_hermitian _ _ _,
    (torus_comm_iff_aux _).mpr (twisted_isTwisted _ _ _)⟩
  left_inv G := by
    obtain ⟨g₀, g₁, g, hg⟩ :=
      (isTwisted_iff_exists_twisted_aux G.2.1).mp ((torus_comm_iff_aux _).mp G.2.2)
    apply Subtype.ext
    simp only
    rw [hg]
    simp
  right_inv p := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp

/-- The Hermitian torus-commutant is real 4-dimensional: `(g₀, g₁) ∈ ℝ²`, `g ∈ ℂ`. -/
theorem finrank_hermitianCommutant : Module.finrank ℝ hermitianCommutant = 4 := by
  rw [hermitianCommutantEquiv.finrank_eq, Module.finrank_prod, Module.finrank_prod,
    Module.finrank_self, Complex.finrank_real_complex]

end

end TwistedClifford
