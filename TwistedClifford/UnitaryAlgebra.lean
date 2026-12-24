module

public import Mathlib
public import TwistedClifford.Basis

@[expose] public section

/-!
# The unitary Lie algebra in the Clifford basis; the action of the six on the members

Let `E` be a Clifford set for `G`.

* `cprod_adj`: `(cprod E S)ᴴ * G = eps S • (G * cprod E S)`, where `eps S` is `-1` on the
  products of two or three members and `1` on the others: the sign of reversing the product.
* `skew_coeff`, `skew_iff_aux` (statement 15, here with a Hermitian hypothesis that is not
  used): for `G ≠ 0` the form is nondegenerate, so `∑ S, d S • cprod E S` is skew for `G` exactly
  when `star (d S) * eps S + d S = 0` for every `S`. The coefficient `d S` is then real on the
  products of two or three members and purely imaginary on the others.
* `skew_trace_zero_iff_aux` (statement 16): the trace of `∑ S, d S • cprod E S` is `4 * d ∅`.
* `lorentz_action_aux` (statement 17): the commutator of `E i * E j` with a member is `0` or
  `±2` times a member; the six real matrices are written out in `lorentz_gen_01` to
  `lorentz_gen_23`. Uniqueness is the linear independence of the members (`gen_indep`).
* `lorentz_action_surjective_aux` (statement 18): the element of `lorentz E` is written down
  from the entries of `A`. Two elements with the same action differ by a matrix commuting with
  the members, which is a scalar (`commutant_scalar_aux`) of trace `0`.

The forms of statements 15 and 16 without the Hermitian hypothesis are `skew_iff_of_ne_zero` and
`skew_trace_zero_iff_of_ne_zero` in `ControlsExt.lean`.
-/

namespace TwistedClifford

open Matrix Complex

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

noncomputable section

/-! ### The adjoint of a product -/

theorem cprod_adj {G : Matrix (Fin 4) (Fin 4) ℂ} {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    (h : IsCliffordFor G E) (S : Finset (Fin 4)) :
    (cprod E S)ᴴ * G = eps S • (G * cprod E S) := by
  have hf : IsCliffordFamily E := h.2
  rcases finset_cases S with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    tca_simp h hf

theorem eps_phase (S : Finset (Fin 4)) :
    (phase S = I ∧ eps S = 1) ∨ (phase S = 1 ∧ eps S = -1) := by
  by_cases hS : S.card = 2 ∨ S.card = 3
  · right
    constructor
    · unfold phase
      exact ite_eq_left hS
    · unfold eps
      exact ite_eq_left hS
  · left
    constructor
    · unfold phase
      exact ite_eq_right hS
    · unfold eps
      exact ite_eq_right hS

theorem skew_expand {G : Matrix (Fin 4) (Fin 4) ℂ} {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    (h : IsCliffordFor G E) (d : Finset (Fin 4) → ℂ) :
    (∑ S, d S • cprod E S)ᴴ * G + G * ∑ S, d S • cprod E S
      = G * ∑ S, (star (d S) * eps S + d S) • cprod E S := by
  rw [Matrix.conjTranspose_sum, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  rw [Matrix.conjTranspose_smul, smul_mul_assoc, cprod_adj h S, smul_smul, mul_smul_comm,
    mul_smul_comm, ← add_smul]

theorem eq_zero_of_mul_eq_zero_of_det {G Y : Matrix (Fin 4) (Fin 4) ℂ} (hdet : G.det ≠ 0)
    (hGY : G * Y = 0) : Y = 0 := by
  calc Y = G⁻¹ * G * Y := by rw [Matrix.nonsing_inv_mul G (Ne.isUnit hdet), one_mul]
    _ = G⁻¹ * (G * Y) := by rw [mul_assoc]
    _ = 0 := by rw [hGY, mul_zero]

/-- Skewness of an expansion, coefficient by coefficient. -/
theorem skew_coeff {G : Matrix (Fin 4) (Fin 4) ℂ} {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    (hne : G ≠ 0) (h : IsCliffordFor G E) (d : Finset (Fin 4) → ℂ) :
    IsSkewFor G (∑ S, d S • cprod E S) ↔ ∀ S, star (d S) * eps S + d S = 0 := by
  have hf : IsCliffordFamily E := h.2
  unfold IsSkewFor
  rw [skew_expand h d]
  constructor
  · intro h0
    exact cprod_indep hf _ (eq_zero_of_mul_eq_zero_of_det (clifford_det_ne_zero h hne) h0)
  · intro h0
    have h1 : ∑ S, (star (d S) * eps S + d S) • cprod E S = 0 :=
      Finset.sum_eq_zero (fun S _ => by rw [h0 S, zero_smul])
    rw [h1, mul_zero]

theorem coeff_of_skew (S : Finset (Fin 4)) {d : ℂ} (hd : star d * eps S + d = 0) :
    d = ((d.re + d.im : ℝ) : ℂ) * phase S := by
  rcases eps_phase S with ⟨hp, he⟩ | ⟨hp, he⟩
  · rw [he, mul_one] at hd
    have hd' : (starRingEnd ℂ) d + d = 0 := hd
    have hre : d.re = 0 := by
      have h1 := congrArg Complex.re hd'
      rw [Complex.add_re, Complex.conj_re, Complex.zero_re] at h1
      linarith
    rw [hp, hre, zero_add]
    apply Complex.ext <;> simp [hre]
  · rw [he, mul_neg, mul_one] at hd
    have hd' : -(starRingEnd ℂ) d + d = 0 := hd
    have him : d.im = 0 := by
      have h1 := congrArg Complex.im hd'
      rw [Complex.add_im, Complex.neg_im, Complex.conj_im, neg_neg, Complex.zero_im] at h1
      linarith
    rw [hp, him, add_zero, mul_one]
    apply Complex.ext <;> simp [him]

theorem coeff_skew (S : Finset (Fin 4)) (r : ℝ) :
    star ((r : ℂ) * phase S) * eps S + (r : ℂ) * phase S = 0 := by
  rcases eps_phase S with ⟨hp, he⟩ | ⟨hp, he⟩ <;> rw [hp, he] <;>
    apply Complex.ext <;> simp

/-- 15 -/
theorem skew_iff_aux {G : Matrix (Fin 4) (Fin 4) ℂ} {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    (hG : Gᴴ = G) (hne : G ≠ 0) (h : IsCliffordFor G E) (X : Matrix (Fin 4) (Fin 4) ℂ) :
    IsSkewFor G X ↔ ∃ c : Finset (Fin 4) → ℝ, X = ∑ S, ((c S : ℂ) * phase S) • cprod E S := by
  have hf : IsCliffordFamily E := h.2
  constructor
  · intro hX
    obtain ⟨d, hd, -⟩ := cprod_basis_aux hf X
    have hd' : X = ∑ S, d S • cprod E S := hd
    rw [hd'] at hX
    have hco := (skew_coeff hne h d).mp hX
    exact ⟨fun S => (d S).re + (d S).im, hd'.trans (Finset.sum_congr rfl (fun S _ =>
      congrArg (fun z : ℂ => z • cprod E S) (coeff_of_skew S (hco S))))⟩
  · rintro ⟨c, rfl⟩
    exact (skew_coeff hne h _).mpr (fun S => coeff_skew S (c S))

theorem trace_sum_cprod {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E)
    (d : Finset (Fin 4) → ℂ) : (∑ S, d S • cprod E S).trace = d ∅ * 4 := by
  rw [Matrix.trace_sum]
  have h3 : ∑ S, (d S • cprod E S).trace = (d ∅ • cprod E ∅).trace :=
    Fintype.sum_eq_single ∅
      (fun S hS => by rw [Matrix.trace_smul, trace_cprod_aux h hS, smul_zero])
  rw [h3, Matrix.trace_smul, cp_e, tr_one, smul_eq_mul]

/-- 16 -/
theorem skew_trace_zero_iff_aux {G : Matrix (Fin 4) (Fin 4) ℂ} {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    (hG : Gᴴ = G) (hne : G ≠ 0) (h : IsCliffordFor G E) (X : Matrix (Fin 4) (Fin 4) ℂ) :
    (IsSkewFor G X ∧ X.trace = 0) ↔
      ∃ c : Finset (Fin 4) → ℝ, c ∅ = 0 ∧ X = ∑ S, ((c S : ℂ) * phase S) • cprod E S := by
  have hf : IsCliffordFamily E := h.2
  have hp : phase ∅ = I := by
    unfold phase
    exact ite_eq_right (by decide)
  constructor
  · rintro ⟨hX, htr⟩
    obtain ⟨c, hc⟩ := (skew_iff_aux hG hne h X).mp hX
    refine ⟨c, ?_, hc⟩
    rw [hc, trace_sum_cprod hf, hp] at htr
    have h4 : ((c ∅ : ℝ) : ℂ) = 0 := by
      rcases mul_eq_zero.mp htr with h5 | h5
      · rcases mul_eq_zero.mp h5 with h6 | h6
        · exact h6
        · exact absurd h6 I_ne_zero
      · norm_num at h5
    exact_mod_cast h4
  · rintro ⟨c, h0, hc⟩
    refine ⟨(skew_iff_aux hG hne h X).mpr ⟨c, hc⟩, ?_⟩
    rw [hc, trace_sum_cprod hf, h0]
    simp

/-! ### The action of the six products of two members -/

theorem real_smul_mat (a : ℝ) (X : Matrix (Fin 4) (Fin 4) ℂ) : a • X = (a : ℂ) • X := by
  ext i j
  simp

theorem real_smul_bracket (a : ℝ) (x K : Matrix (Fin 4) (Fin 4) ℂ) :
    (a • x) * K - K * (a • x) = (a : ℂ) • (x * K - K * x) := by
  rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]
  exact real_smul_mat a _

theorem trace_pair {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E)
    {i j : Fin 4} (hij : i ≠ j) : (E i * E j).trace = 0 := by
  refine trace_zero_of_anti (h.1 i) (eta_ne_zero i) ?_
  rw [mul_assoc (E i) (E j) (E i), cf_anti h (Ne.symm hij), mul_neg, neg_neg]

/-- The four members are linearly independent. -/
theorem gen_indep {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E)
    (a : Fin 4 → ℂ) (ha : ∑ l, a l • E l = 0) (m : Fin 4) : a m = 0 := by
  have h1 : (E m * ∑ l, a l • E l).trace = 0 := by
    rw [ha, mul_zero, Matrix.trace_zero]
  have h2 : (E m * ∑ l, a l • E l).trace = ∑ l, a l * (E m * E l).trace := by
    rw [Finset.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
  have h3 : ∑ l, a l * (E m * E l).trace = a m * (E m * E m).trace :=
    Fintype.sum_eq_single m (fun l hl => by rw [trace_pair h (Ne.symm hl), mul_zero])
  rw [h2, h3, h.1 m, Matrix.trace_smul, tr_one, smul_eq_mul] at h1
  rcases mul_eq_zero.mp h1 with h4 | h4
  · exact h4
  · exfalso
    rcases mul_eq_zero.mp h4 with h5 | h5
    · exact eta_ne_zero m h5
    · norm_num at h5

theorem lorentz_gen_01 {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E) :
    ∃ A : Matrix (Fin 4) (Fin 4) ℝ, Aᵀ * etaR + etaR * A = 0 ∧
      ∀ k, E 0 * E 1 * E k - E k * (E 0 * E 1) = ∑ l, (A l k : ℂ) • E l := by
  refine ⟨!![0, 2, 0, 0; -2, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0], ?_, ?_⟩
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp [etaR, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  · intro k
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp [Fin.sum_univ_four] <;> (try tc_simp h) <;> (try module)

theorem lorentz_gen_02 {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E) :
    ∃ A : Matrix (Fin 4) (Fin 4) ℝ, Aᵀ * etaR + etaR * A = 0 ∧
      ∀ k, E 0 * E 2 * E k - E k * (E 0 * E 2) = ∑ l, (A l k : ℂ) • E l := by
  refine ⟨!![0, 0, 2, 0; 0, 0, 0, 0; -2, 0, 0, 0; 0, 0, 0, 0], ?_, ?_⟩
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp [etaR, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  · intro k
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp [Fin.sum_univ_four] <;> (try tc_simp h) <;> (try module)

theorem lorentz_gen_03 {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E) :
    ∃ A : Matrix (Fin 4) (Fin 4) ℝ, Aᵀ * etaR + etaR * A = 0 ∧
      ∀ k, E 0 * E 3 * E k - E k * (E 0 * E 3) = ∑ l, (A l k : ℂ) • E l := by
  refine ⟨!![0, 0, 0, -2; 0, 0, 0, 0; 0, 0, 0, 0; -2, 0, 0, 0], ?_, ?_⟩
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp [etaR, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  · intro k
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp [Fin.sum_univ_four] <;> (try tc_simp h) <;> (try module)

theorem lorentz_gen_12 {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E) :
    ∃ A : Matrix (Fin 4) (Fin 4) ℝ, Aᵀ * etaR + etaR * A = 0 ∧
      ∀ k, E 1 * E 2 * E k - E k * (E 1 * E 2) = ∑ l, (A l k : ℂ) • E l := by
  refine ⟨!![0, 0, 0, 0; 0, 0, 2, 0; 0, -2, 0, 0; 0, 0, 0, 0], ?_, ?_⟩
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp [etaR, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  · intro k
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp [Fin.sum_univ_four] <;> (try tc_simp h) <;> (try module)

theorem lorentz_gen_13 {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E) :
    ∃ A : Matrix (Fin 4) (Fin 4) ℝ, Aᵀ * etaR + etaR * A = 0 ∧
      ∀ k, E 1 * E 3 * E k - E k * (E 1 * E 3) = ∑ l, (A l k : ℂ) • E l := by
  refine ⟨!![0, 0, 0, 0; 0, 0, 0, -2; 0, 0, 0, 0; 0, -2, 0, 0], ?_, ?_⟩
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp [etaR, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  · intro k
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp [Fin.sum_univ_four] <;> (try tc_simp h) <;> (try module)

theorem lorentz_gen_23 {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E) :
    ∃ A : Matrix (Fin 4) (Fin 4) ℝ, Aᵀ * etaR + etaR * A = 0 ∧
      ∀ k, E 2 * E 3 * E k - E k * (E 2 * E 3) = ∑ l, (A l k : ℂ) • E l := by
  refine ⟨!![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, -2; 0, 0, -2, 0], ?_, ?_⟩
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp [etaR, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  · intro k
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp [Fin.sum_univ_four] <;> (try tc_simp h) <;> (try module)

theorem lorentz_gen {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E)
    {i j : Fin 4} (hij : i < j) :
    ∃ A : Matrix (Fin 4) (Fin 4) ℝ, Aᵀ * etaR + etaR * A = 0 ∧
      ∀ k, E i * E j * E k - E k * (E i * E j) = ∑ l, (A l k : ℂ) • E l := by
  have hc : ∀ i j : Fin 4, i < j → (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨
      (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by decide
  rcases hc i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩
  · exact lorentz_gen_01 h
  · exact lorentz_gen_02 h
  · exact lorentz_gen_03 h
  · exact lorentz_gen_12 h
  · exact lorentz_gen_13 h
  · exact lorentz_gen_23 h

theorem lorentz_exists {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E)
    {B : Matrix (Fin 4) (Fin 4) ℂ} (hB : B ∈ lorentz E) :
    ∃ A : Matrix (Fin 4) (Fin 4) ℝ, Aᵀ * etaR + etaR * A = 0 ∧
      ∀ k, B * E k - E k * B = ∑ l, (A l k : ℂ) • E l := by
  unfold lorentz at hB
  induction hB using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, j, hij, rfl⟩ := hx
    exact lorentz_gen h hij
  | zero =>
    exact ⟨0, by simp, fun k => by simp⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨A1, hA1, hx⟩ := ihx
    obtain ⟨A2, hA2, hy⟩ := ihy
    refine ⟨A1 + A2, ?_, fun k => ?_⟩
    · have e1 : (A1 + A2)ᵀ * etaR + etaR * (A1 + A2)
          = (A1ᵀ * etaR + etaR * A1) + (A2ᵀ * etaR + etaR * A2) := by
        rw [Matrix.transpose_add, add_mul, mul_add]
        abel
      rw [e1, hA1, hA2, add_zero]
    · have e : (x + y) * E k - E k * (x + y) = (x * E k - E k * x) + (y * E k - E k * y) := by
        rw [add_mul, mul_add]
        abel
      rw [e, hx k, hy k, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [Matrix.add_apply, Complex.ofReal_add, add_smul]
  | smul a x _ ih =>
    obtain ⟨A, hA, hx⟩ := ih
    refine ⟨a • A, ?_, fun k => ?_⟩
    · rw [Matrix.transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, hA, smul_zero]
    · refine (real_smul_bracket a x (E k)).trans ?_
      rw [hx k, Finset.smul_sum]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul, smul_smul]

/-- 17 -/
theorem lorentz_action_aux {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E)
    {B : Matrix (Fin 4) (Fin 4) ℂ} (hB : B ∈ lorentz E) :
    ∃! A : Matrix (Fin 4) (Fin 4) ℝ, Aᵀ * etaR + etaR * A = 0 ∧
      ∀ k, B * E k - E k * B = ∑ l, (A l k : ℂ) • E l := by
  obtain ⟨A, hA, hAk⟩ := lorentz_exists h hB
  refine ⟨A, ⟨hA, hAk⟩, ?_⟩
  intro A' hA'
  have hA'k : ∀ k, B * E k - E k * B = ∑ l, (A' l k : ℂ) • E l := hA'.2
  ext l k
  have h0 : ∑ l, ((A' l k : ℂ) - (A l k : ℂ)) • E l = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [← hA'k k, ← hAk k, sub_self]
  have h1 : ((A' l k : ℝ) : ℂ) - (A l k : ℂ) = 0 := gen_indep h _ h0 l
  have h2 : ((A' l k : ℝ) : ℂ) = (A l k : ℂ) := sub_eq_zero.mp h1
  exact_mod_cast h2

/-! ### Surjectivity -/

theorem lorentz_trace {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E)
    {B : Matrix (Fin 4) (Fin 4) ℂ} (hB : B ∈ lorentz E) : B.trace = 0 := by
  unfold lorentz at hB
  induction hB using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, j, hij, rfl⟩ := hx
    exact trace_pair h (ne_of_lt hij)
  | zero => simp
  | add x y _ _ ihx ihy => rw [Matrix.trace_add, ihx, ihy, add_zero]
  | smul a x _ ih => rw [Matrix.trace_smul, ih, smul_zero]

theorem lorentz_gen_mem (E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) {i j : Fin 4} (hij : i < j) :
    E i * E j ∈ lorentz E := Submodule.subset_span ⟨i, j, hij, rfl⟩

theorem etaR_rel {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : Aᵀ * etaR + etaR * A = 0) :
    A 0 0 = 0 ∧ A 1 1 = 0 ∧ A 2 2 = 0 ∧ A 3 3 = 0 ∧ A 1 0 = -A 0 1 ∧ A 2 0 = -A 0 2 ∧
      A 2 1 = -A 1 2 ∧ A 3 0 = A 0 3 ∧ A 3 1 = A 1 3 ∧ A 3 2 = A 2 3 := by
  have e : ∀ l k : Fin 4, (Aᵀ * etaR + etaR * A) l k = (0 : Matrix (Fin 4) (Fin 4) ℝ) l k :=
    fun l k => congrFun (congrFun hA l) k
  have e00 := e 0 0
  have e11 := e 1 1
  have e22 := e 2 2
  have e33 := e 3 3
  have e01 := e 0 1
  have e02 := e 0 2
  have e12 := e 1 2
  have e03 := e 0 3
  have e13 := e 1 3
  have e23 := e 2 3
  simp [etaR, Matrix.mul_apply, Fin.sum_univ_four] at e00 e11 e22 e33 e01 e02 e12 e03 e13 e23
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem lorentz_surj_exists {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E)
    {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : Aᵀ * etaR + etaR * A = 0) :
    ∃ B : Matrix (Fin 4) (Fin 4) ℂ, B ∈ lorentz E ∧
      ∀ k, B * E k - E k * B = ∑ l, (A l k : ℂ) • E l := by
  obtain ⟨h00, h11, h22, h33, h10, h20, h21, h30, h31, h32⟩ := etaR_rel hA
  refine ⟨(A 0 1 / 2) • (E 0 * E 1) + (A 0 2 / 2) • (E 0 * E 2) + (-(A 0 3) / 2) • (E 0 * E 3)
    + (A 1 2 / 2) • (E 1 * E 2) + (-(A 1 3) / 2) • (E 1 * E 3)
    + (-(A 2 3) / 2) • (E 2 * E 3), ?_, ?_⟩
  · refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.add_mem _ ?_ ?_) ?_) ?_) ?_) ?_ <;>
      exact Submodule.smul_mem _ _ (lorentz_gen_mem E (by decide))
  · intro k
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [Fin.sum_univ_four, h00, h11, h22, h33, h10, h20, h21, h30, h31, h32,
        real_smul_mat, add_mul, mul_add, smul_mul_assoc, mul_smul_comm] <;>
      tc_simp h <;> push_cast <;> module

/-- 18 -/
theorem lorentz_action_surjective_aux {E : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsCliffordFamily E)
    {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : Aᵀ * etaR + etaR * A = 0) :
    ∃! B : Matrix (Fin 4) (Fin 4) ℂ, B ∈ lorentz E ∧
      ∀ k, B * E k - E k * B = ∑ l, (A l k : ℂ) • E l := by
  obtain ⟨B, hBmem, hBk⟩ := lorentz_surj_exists h hA
  refine ⟨B, ⟨hBmem, hBk⟩, ?_⟩
  intro B' hB'
  have hB'mem : B' ∈ lorentz E := hB'.1
  have hB'k : ∀ k, B' * E k - E k * B' = ∑ l, (A l k : ℂ) • E l := hB'.2
  have hD : ∀ i, (B' - B) * E i = E i * (B' - B) := by
    intro i
    have e3 : B' * E i - E i * B' = B * E i - E i * B := (hB'k i).trans (hBk i).symm
    rw [sub_mul, mul_sub]
    calc B' * E i - B * E i
        = (B' * E i - E i * B') - (B * E i - E i * B) + (E i * B' - E i * B) := by abel
      _ = E i * B' - E i * B := by rw [e3, sub_self, zero_add]
  obtain ⟨c, hc⟩ := commutant_scalar_aux h.1 h.2 hD
  have ht : (B' - B).trace = 0 := lorentz_trace h (Submodule.sub_mem _ hB'mem hBmem)
  rw [hc, Matrix.trace_smul, tr_one, smul_eq_mul] at ht
  have hc0 : c = 0 := by
    rcases mul_eq_zero.mp ht with h5 | h5
    · exact h5
    · norm_num at h5
  rw [hc0, zero_smul] at hc
  exact sub_eq_zero.mp hc

end

end TwistedClifford
