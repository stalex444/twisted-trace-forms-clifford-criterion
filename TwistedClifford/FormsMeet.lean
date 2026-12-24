module

public import Mathlib
public import TwistedClifford.Controls

@[expose] public section

namespace TwistedClifford

open Matrix Complex

/-!
# The operators skew, or self-adjoint, for two twisted forms (statements 23, 24)

* `extB_skew_eqs`: the entries of `Xᴴ * G + G * X = 0` for `G = twisted g₀ g₁ g`.
* `extB_skew_inter`, `skew_inter_iff`: if `a₀ * b₁ ≠ a₁ * b₀` and `b * star a` is not real, the
  matrices skew for both `twisted a₀ a₁ a` and `twisted b₀ b₁ b` are exactly the `I • D x`. For
  each pair of off-diagonal entries, `X i j` and the conjugate of `X j i` solve a `2 × 2` linear
  system whose determinant is nonzero under the two conditions (`extB_solve`, `extB_det_ne`),
  and the diagonal entries are then forced. Neither form is assumed nondegenerate: the two
  conditions give, at each real place, a nonzero entry of one of the forms, and `a ≠ 0`.
* `selfAdjoint_inter_iff`: the same for self-adjoint matrices and `D x`, through `X ↦ I • X`
  (`skewI_iff`).
* `skew_inter_iff_sharp_aux` (statement 23): conversely, if `a₀ * b₁ = a₁ * b₀` a nonzero
  matrix supported on the entries `(0,1)`, `(1,0)` is skew for both forms (`extB_real_dep`,
  `extB_skew_mixed`), and if `b * star a` is real a nonzero matrix supported on the entry
  `(3,2)` is (`extB_complex_dep`, `extB_skew_block`). Neither is an `I • D x`.

The self-adjoint form of the converse, statement 24, is `selfAdjoint_inter_iff_sharp_aux` in
`ControlsExt.lean`. Helper lemmas carry the prefix `extB_`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ### The entries of the skew condition for a twisted form -/

theorem extB_tw_row0 (g₀ g₁ : ℝ) (g : ℂ) (X : Matrix (Fin 4) (Fin 4) ℂ) (j : Fin 4) :
    (twisted g₀ g₁ g * X) 0 j = (g₀ : ℂ) * X 0 j := by
  simp [twisted, Matrix.mul_apply, Fin.sum_univ_four]

theorem extB_tw_row1 (g₀ g₁ : ℝ) (g : ℂ) (X : Matrix (Fin 4) (Fin 4) ℂ) (j : Fin 4) :
    (twisted g₀ g₁ g * X) 1 j = (g₁ : ℂ) * X 1 j := by
  simp [twisted, Matrix.mul_apply, Fin.sum_univ_four]

theorem extB_tw_row2 (g₀ g₁ : ℝ) (g : ℂ) (X : Matrix (Fin 4) (Fin 4) ℂ) (j : Fin 4) :
    (twisted g₀ g₁ g * X) 2 j = g * X 3 j := by
  simp [twisted, Matrix.mul_apply, Fin.sum_univ_four]

theorem extB_tw_row3 (g₀ g₁ : ℝ) (g : ℂ) (X : Matrix (Fin 4) (Fin 4) ℂ) (j : Fin 4) :
    (twisted g₀ g₁ g * X) 3 j = star g * X 2 j := by
  simp [twisted, Matrix.mul_apply, Fin.sum_univ_four]

/-- For a Hermitian `G`, `X` is skew exactly when `G * X` is skew-Hermitian; entrywise. -/
theorem extB_skew_apply {G X : Matrix (Fin 4) (Fin 4) ℂ} (hG : Gᴴ = G) (h : IsSkewFor G X)
    (i j : Fin 4) : star ((G * X) j i) + (G * X) i j = 0 := by
  have h' : (G * X)ᴴ + G * X = 0 := by
    rw [Matrix.conjTranspose_mul, hG]
    exact h
  have e := congrFun (congrFun h' i) j
  rw [Matrix.add_apply, Matrix.conjTranspose_apply, Matrix.zero_apply] at e
  exact e

/-- The ten entries of the skew condition on and above the diagonal. -/
theorem extB_skew_eqs {g₀ g₁ : ℝ} {g : ℂ} {X : Matrix (Fin 4) (Fin 4) ℂ}
    (h : IsSkewFor (twisted g₀ g₁ g) X) :
    ((g₀ : ℂ) * (starRingEnd ℂ (X 0 0) + X 0 0) = 0) ∧
    ((g₁ : ℂ) * starRingEnd ℂ (X 1 0) + (g₀ : ℂ) * X 0 1 = 0) ∧
    (starRingEnd ℂ g * starRingEnd ℂ (X 3 0) + (g₀ : ℂ) * X 0 2 = 0) ∧
    (g * starRingEnd ℂ (X 2 0) + (g₀ : ℂ) * X 0 3 = 0) ∧
    ((g₁ : ℂ) * (starRingEnd ℂ (X 1 1) + X 1 1) = 0) ∧
    (starRingEnd ℂ g * starRingEnd ℂ (X 3 1) + (g₁ : ℂ) * X 1 2 = 0) ∧
    (g * starRingEnd ℂ (X 2 1) + (g₁ : ℂ) * X 1 3 = 0) ∧
    (starRingEnd ℂ g * starRingEnd ℂ (X 3 2) + g * X 3 2 = 0) ∧
    (g * starRingEnd ℂ (X 2 2) + g * X 3 3 = 0) ∧
    (g * starRingEnd ℂ (X 2 3) + starRingEnd ℂ g * X 2 3 = 0) := by
  have e := extB_skew_apply (twisted_hermitian g₀ g₁ g) h
  have e00 := e 0 0
  have e01 := e 0 1
  have e02 := e 0 2
  have e03 := e 0 3
  have e11 := e 1 1
  have e12 := e 1 2
  have e13 := e 1 3
  have e22 := e 2 2
  have e23 := e 2 3
  have e33 := e 3 3
  simp only [extB_tw_row0, extB_tw_row1, extB_tw_row2, extB_tw_row3, Complex.star_def, map_mul,
    Complex.conj_ofReal, Complex.conj_conj] at e00 e01 e02 e03 e11 e12 e13 e22 e23 e33
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination e00
  · linear_combination e01
  · linear_combination e02
  · linear_combination e03
  · linear_combination e11
  · linear_combination e12
  · linear_combination e13
  · linear_combination e22
  · linear_combination e23
  · linear_combination e33

/-! ### Small linear algebra -/

theorem extB_solve {u v u' v' p q : ℂ} (hd : u * v' - u' * v ≠ 0) (h1 : v * q + u * p = 0)
    (h2 : v' * q + u' * p = 0) : p = 0 ∧ q = 0 := by
  have hp : (u * v' - u' * v) * p = 0 := by linear_combination v' * h1 - v * h2
  have hq : (u * v' - u' * v) * q = 0 := by linear_combination u * h2 - u' * h1
  exact ⟨(mul_eq_zero.mp hp).resolve_left hd, (mul_eq_zero.mp hq).resolve_left hd⟩

theorem extB_det_ne {s t : ℝ} {a b : ℂ} (hΔ : b.im * a.re - b.re * a.im ≠ 0)
    (hst : s ≠ 0 ∨ t ≠ 0) : (s : ℂ) * b - (t : ℂ) * a ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  have him := congrArg Complex.im h0
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.zero_re, Complex.zero_im] at hre him
  have hs : s * (b.im * a.re - b.re * a.im) = 0 := by
    linear_combination a.re * him - a.im * hre
  have ht : t * (b.im * a.re - b.re * a.im) = 0 := by
    linear_combination b.re * him - b.im * hre
  rcases hst with h | h
  · exact h ((mul_eq_zero.mp hs).resolve_right hΔ)
  · exact h ((mul_eq_zero.mp ht).resolve_right hΔ)

/-- A matrix with zero off-diagonal entries and the right diagonal is `I • D x`. -/
theorem extB_eq_ID {X : Matrix (Fin 4) (Fin 4) ℂ} {x : ℝ × ℝ × ℂ}
    (hoff : ∀ i j : Fin 4, i ≠ j → X i j = 0) (h0 : X 0 0 = I * (x.1 : ℂ))
    (h1 : X 1 1 = I * (x.2.1 : ℂ)) (h2 : X 2 2 = I * x.2.2) (h3 : X 3 3 = I * star x.2.2) :
    X = I • D x := by
  have key : ∀ i : Fin 4, X i i = I * dvec x i := by
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul]
  unfold D
  rcases eq_or_ne i j with hij | hij
  · rw [← hij, Matrix.diagonal_apply_eq]
    exact key i
  · rw [Matrix.diagonal_apply_ne _ hij, mul_zero]
    exact hoff i j hij

/-! ### Statement 23, from the two conditions -/

theorem extB_skew_inter {a₀ a₁ b₀ b₁ : ℝ} {a b : ℂ}
    (hreal : a₀ * b₁ ≠ a₁ * b₀) (hcomplex : (b * star a).im ≠ 0)
    {X : Matrix (Fin 4) (Fin 4) ℂ} (hA : IsSkewFor (twisted a₀ a₁ a) X)
    (hB : IsSkewFor (twisted b₀ b₁ b) X) : ∃ x : ℝ × ℝ × ℂ, X = I • D x := by
  obtain ⟨pa00, pa01, pa02, pa03, pa11, pa12, pa13, pa22, pa23, pa33⟩ := extB_skew_eqs hA
  obtain ⟨pb00, pb01, pb02, pb03, pb11, pb12, pb13, pb22, pb23, pb33⟩ := extB_skew_eqs hB
  -- the two nondegeneracy conditions
  have hΔ : b.im * a.re - b.re * a.im ≠ 0 := by
    intro h0
    apply hcomplex
    rw [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    linarith
  have hΔ' : (starRingEnd ℂ b).im * (starRingEnd ℂ a).re -
      (starRingEnd ℂ b).re * (starRingEnd ℂ a).im ≠ 0 := by
    simp only [Complex.conj_re, Complex.conj_im]
    intro h0
    apply hΔ
    linarith
  have hr0 : a₀ ≠ 0 ∨ b₀ ≠ 0 := by
    rcases eq_or_ne a₀ 0 with h | h
    · right
      intro hb
      exact hreal (by rw [h, hb]; ring)
    · exact Or.inl h
  have hr1 : a₁ ≠ 0 ∨ b₁ ≠ 0 := by
    rcases eq_or_ne a₁ 0 with h | h
    · right
      intro hb
      exact hreal (by rw [h, hb]; ring)
    · exact Or.inl h
  have ha : a ≠ 0 := by
    rintro rfl
    apply hΔ
    simp
  -- the determinants of the seven 2 × 2 systems
  have d01 : (a₀ : ℂ) * (b₁ : ℂ) - (b₀ : ℂ) * (a₁ : ℂ) ≠ 0 := by
    intro h
    apply hreal
    have h' : a₀ * b₁ - b₀ * a₁ = 0 := by exact_mod_cast h
    linarith
  have d0c : (a₀ : ℂ) * starRingEnd ℂ b - (b₀ : ℂ) * starRingEnd ℂ a ≠ 0 := extB_det_ne hΔ' hr0
  have d0 : (a₀ : ℂ) * b - (b₀ : ℂ) * a ≠ 0 := extB_det_ne hΔ hr0
  have d1c : (a₁ : ℂ) * starRingEnd ℂ b - (b₁ : ℂ) * starRingEnd ℂ a ≠ 0 := extB_det_ne hΔ' hr1
  have d1 : (a₁ : ℂ) * b - (b₁ : ℂ) * a ≠ 0 := extB_det_ne hΔ hr1
  have dcc : a * starRingEnd ℂ b - b * starRingEnd ℂ a ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.zero_im] at him
    apply hΔ
    linarith
  have dcc' : starRingEnd ℂ a * b - starRingEnd ℂ b * a ≠ 0 := by
    intro h
    apply dcc
    linear_combination -h
  -- the off-diagonal entries
  obtain ⟨x01, x10c⟩ := extB_solve d01 pa01 pb01
  obtain ⟨x02, x30c⟩ := extB_solve d0c pa02 pb02
  obtain ⟨x03, x20c⟩ := extB_solve d0 pa03 pb03
  obtain ⟨x12, x31c⟩ := extB_solve d1c pa12 pb12
  obtain ⟨x13, x21c⟩ := extB_solve d1 pa13 pb13
  obtain ⟨x32, -⟩ := extB_solve dcc pa22 pb22
  obtain ⟨x23, -⟩ := extB_solve dcc' pa33 pb33
  have x10 : X 1 0 = 0 := (map_eq_zero (starRingEnd ℂ)).mp x10c
  have x30 : X 3 0 = 0 := (map_eq_zero (starRingEnd ℂ)).mp x30c
  have x20 : X 2 0 = 0 := (map_eq_zero (starRingEnd ℂ)).mp x20c
  have x31 : X 3 1 = 0 := (map_eq_zero (starRingEnd ℂ)).mp x31c
  have x21 : X 2 1 = 0 := (map_eq_zero (starRingEnd ℂ)).mp x21c
  have hoff : ∀ i j : Fin 4, i ≠ j → X i j = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd rfl hij
        | exact x01
        | exact x02
        | exact x03
        | exact x10
        | exact x12
        | exact x13
        | exact x20
        | exact x21
        | exact x23
        | exact x30
        | exact x31
        | exact x32
  -- the diagonal entries
  have r00 : starRingEnd ℂ (X 0 0) + X 0 0 = 0 := by
    rcases hr0 with h | h
    · exact (mul_eq_zero.mp pa00).resolve_left (Complex.ofReal_ne_zero.mpr h)
    · exact (mul_eq_zero.mp pb00).resolve_left (Complex.ofReal_ne_zero.mpr h)
  have r11 : starRingEnd ℂ (X 1 1) + X 1 1 = 0 := by
    rcases hr1 with h | h
    · exact (mul_eq_zero.mp pa11).resolve_left (Complex.ofReal_ne_zero.mpr h)
    · exact (mul_eq_zero.mp pb11).resolve_left (Complex.ofReal_ne_zero.mpr h)
  have r23 : starRingEnd ℂ (X 2 2) + X 3 3 = 0 := by
    have h : a * (starRingEnd ℂ (X 2 2) + X 3 3) = 0 := by linear_combination pa23
    exact (mul_eq_zero.mp h).resolve_left ha
  have re00 : (X 0 0).re = 0 := by
    have h := congrArg Complex.re r00
    simp only [Complex.add_re, Complex.conj_re, Complex.zero_re] at h
    linarith
  have re11 : (X 1 1).re = 0 := by
    have h := congrArg Complex.re r11
    simp only [Complex.add_re, Complex.conj_re, Complex.zero_re] at h
    linarith
  have e00 : X 0 0 = I * (((X 0 0).im : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [re00]
  have e11 : X 1 1 = I * (((X 1 1).im : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [re11]
  have e22 : X 2 2 = I * (-I * X 2 2) := by
    linear_combination (X 2 2) * Complex.I_mul_I
  have e33 : X 3 3 = I * star (-I * X 2 2) := by
    simp only [Complex.star_def, map_mul, map_neg, Complex.conj_I]
    linear_combination r23 - (starRingEnd ℂ (X 2 2)) * Complex.I_mul_I
  exact ⟨((X 0 0).im, (X 1 1).im, -I * X 2 2), extB_eq_ID hoff e00 e11 e22 e33⟩

/-- Statement 23 in the direction from the two conditions. -/
theorem skew_inter_iff {a₀ a₁ b₀ b₁ : ℝ} {a b : ℂ}
    (hreal : a₀ * b₁ ≠ a₁ * b₀) (hcomplex : (b * star a).im ≠ 0)
    (X : Matrix (Fin 4) (Fin 4) ℂ) :
    (IsSkewFor (twisted a₀ a₁ a) X ∧ IsSkewFor (twisted b₀ b₁ b) X) ↔
      ∃ x : ℝ × ℝ × ℂ, X = I • D x := by
  constructor
  · rintro ⟨hA, hB⟩
    exact extB_skew_inter hreal hcomplex hA hB
  · rintro ⟨x, rfl⟩
    exact ⟨(torus_skewI_iff _).mpr (twisted_isTwisted a₀ a₁ a) x,
      (torus_skewI_iff _).mpr (twisted_isTwisted b₀ b₁ b) x⟩

/-! ### Statement 24, from the two conditions -/

/-- Statement 24 in the direction from the two conditions. -/
theorem selfAdjoint_inter_iff {a₀ a₁ b₀ b₁ : ℝ} {a b : ℂ}
    (hreal : a₀ * b₁ ≠ a₁ * b₀) (hcomplex : (b * star a).im ≠ 0)
    (X : Matrix (Fin 4) (Fin 4) ℂ) :
    (IsSelfAdjointFor (twisted a₀ a₁ a) X ∧ IsSelfAdjointFor (twisted b₀ b₁ b) X) ↔
      ∃ x : ℝ × ℝ × ℂ, X = D x := by
  constructor
  · rintro ⟨hA, hB⟩
    obtain ⟨x, hx⟩ := (skew_inter_iff hreal hcomplex (I • X)).mp
      ⟨(skewI_iff X _).mpr hA, (skewI_iff X _).mpr hB⟩
    refine ⟨x, ?_⟩
    have e : ∀ M : Matrix (Fin 4) (Fin 4) ℂ, (-I) • (I • M) = M := fun M => by
      rw [smul_smul, neg_mul, I_mul_I, neg_neg, one_smul]
    calc X = (-I) • (I • X) := (e X).symm
      _ = (-I) • (I • D x) := by rw [hx]
      _ = D x := e _
  · rintro ⟨x, rfl⟩
    exact ⟨(torus_comm_iff_aux _).mpr (twisted_isTwisted a₀ a₁ a) x,
      (torus_comm_iff_aux _).mpr (twisted_isTwisted b₀ b₁ b) x⟩

/-! ### Statement 23: the two conditions are necessary -/

theorem extB_skew_mixed {g₀ g₁ p q : ℝ} (g : ℂ) (h : g₁ * q + g₀ * p = 0) :
    IsSkewFor (twisted g₀ g₁ g)
      !![0, (p : ℂ), 0, 0; (q : ℂ), 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
  have hc : (g₁ : ℂ) * (q : ℂ) + (g₀ : ℂ) * (p : ℂ) = 0 := by exact_mod_cast h
  unfold IsSkewFor
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [twisted, Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply] <;>
    linear_combination hc

theorem extB_skew_block {g₀ g₁ : ℝ} {g w : ℂ}
    (h : starRingEnd ℂ g * starRingEnd ℂ w + g * w = 0) :
    IsSkewFor (twisted g₀ g₁ g)
      !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, w, 0] := by
  unfold IsSkewFor
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [twisted, Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply]
  linear_combination h

theorem extB_real_dep {a₀ a₁ b₀ b₁ : ℝ} (h : a₀ * b₁ = a₁ * b₀) :
    ∃ p q : ℝ, (p ≠ 0 ∨ q ≠ 0) ∧ a₁ * q + a₀ * p = 0 ∧ b₁ * q + b₀ * p = 0 := by
  by_cases ha : a₀ = 0 ∧ a₁ = 0
  · obtain ⟨ha0, ha1⟩ := ha
    by_cases hb : b₀ = 0 ∧ b₁ = 0
    · obtain ⟨hb0, hb1⟩ := hb
      exact ⟨1, 0, Or.inl one_ne_zero, (by rw [ha0, ha1]; ring), (by rw [hb0, hb1]; ring)⟩
    · refine ⟨b₁, -b₀, ?_, (by rw [ha0, ha1]; ring), (by ring)⟩
      by_cases h1 : b₁ = 0
      · right
        intro h0
        exact hb ⟨neg_eq_zero.mp h0, h1⟩
      · exact Or.inl h1
  · refine ⟨a₁, -a₀, ?_, (by ring), (by linear_combination -h)⟩
    by_cases h1 : a₁ = 0
    · right
      intro h0
      exact ha ⟨neg_eq_zero.mp h0, h1⟩
    · exact Or.inl h1

theorem extB_complex_dep_aux {a b : ℂ} (ha : a ≠ 0)
    (hk : b * starRingEnd ℂ a = starRingEnd ℂ b * a) :
    ∃ w : ℂ, w ≠ 0 ∧ starRingEnd ℂ a * starRingEnd ℂ w + a * w = 0 ∧
      starRingEnd ℂ b * starRingEnd ℂ w + b * w = 0 := by
  refine ⟨I * starRingEnd ℂ a, mul_ne_zero I_ne_zero ((map_ne_zero _).mpr ha), ?_, ?_⟩
  · simp only [map_mul, Complex.conj_I, Complex.conj_conj]
    ring
  · simp only [map_mul, Complex.conj_I, Complex.conj_conj]
    linear_combination I * hk

theorem extB_complex_dep {a b : ℂ} (h : (b * star a).im = 0) :
    ∃ w : ℂ, w ≠ 0 ∧ starRingEnd ℂ a * starRingEnd ℂ w + a * w = 0 ∧
      starRingEnd ℂ b * starRingEnd ℂ w + b * w = 0 := by
  have h2 : b.im * a.re - b.re * a.im = 0 := by
    rw [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im] at h
    linarith
  have hk : b * starRingEnd ℂ a = starRingEnd ℂ b * a := by
    apply Complex.ext <;>
      simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im] <;>
      linarith
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · exact ⟨1, one_ne_zero, (by rw [ha]; simp), (by rw [hb]; simp)⟩
    · obtain ⟨w, hw, e1, e2⟩ := extB_complex_dep_aux (a := b) (b := a) hb (by rw [ha]; simp)
      exact ⟨w, hw, e2, e1⟩
  · exact extB_complex_dep_aux ha hk

/-- 23 -/
theorem skew_inter_iff_sharp_aux (a₀ a₁ b₀ b₁ : ℝ) (a b : ℂ) :
    (∀ X : Matrix (Fin 4) (Fin 4) ℂ,
      (IsSkewFor (twisted a₀ a₁ a) X ∧ IsSkewFor (twisted b₀ b₁ b) X) ↔
        ∃ x : ℝ × ℝ × ℂ, X = I • D x) ↔
      (a₀ * b₁ ≠ a₁ * b₀ ∧ (b * star a).im ≠ 0) := by
  constructor
  · intro hall
    refine ⟨fun hreal => ?_, fun hcomplex => ?_⟩
    · obtain ⟨p, q, hpq, ea, eb⟩ := extB_real_dep hreal
      obtain ⟨x, hx⟩ := (hall _).mp ⟨extB_skew_mixed a ea, extB_skew_mixed b eb⟩
      have h01 := congrFun (congrFun hx 0) 1
      have h10 := congrFun (congrFun hx 1) 0
      rcases hpq with hp | hq
      · exact hp (by simpa [D, Matrix.diagonal] using h01)
      · exact hq (by simpa [D, Matrix.diagonal] using h10)
    · obtain ⟨w, hw, ea, eb⟩ := extB_complex_dep hcomplex
      obtain ⟨x, hx⟩ := (hall _).mp ⟨extB_skew_block ea, extB_skew_block eb⟩
      have h32 := congrFun (congrFun hx 3) 2
      exact hw (by simpa [D, Matrix.diagonal] using h32)
  · rintro ⟨h1, h2⟩ X
    exact skew_inter_iff h1 h2 X

end TwistedClifford
