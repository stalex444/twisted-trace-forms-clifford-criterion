module

public import TwistedClifford.Existence
public import TwistedClifford.NonExistence
public import TwistedClifford.Quartic

@[expose] public section

/-!
# Clifford sets for the twisted trace forms: the main statements

For `twisted g₀ g₁ g = diag(g₀, g₁) ⊕ [[0, g], [star g, 0]]` (the Hermitian forms compatible with
the multiplication torus `D`, `Torus.lean`): existence of a self-adjoint square root of `-1`
(`exists_timelike_iff_of_ne_zero`), of a full Clifford set (`exists_clifford_iff_of_ne_zero`),
the quartic instance (`quartic_tick_clifford_of_ne_zero`), and the joined statement
`torus_clifford_iff_of_det_ne_zero`. Uniqueness of the form (`form_unique_of_det_ne_zero`) and
the scalar commutant (`commutant_scalar_aux`) are in `Unique.lean`; sharpened forms and the
hypothesis controls are in `Controls.lean`.
-/

open Matrix Complex

namespace TwistedClifford

noncomputable section

theorem exists_timelike_iff_of_ne_zero (g₀ g₁ : ℝ) (g : ℂ) (h₀ : g₀ ≠ 0) (h₁ : g₁ ≠ 0) :
    (∃ E, IsSelfAdjointFor (twisted g₀ g₁ g) E ∧ E * E = -1) ↔ g₀ * g₁ < 0 := by
  constructor
  · rintro ⟨E, hsa, hsq⟩
    rcases h₀.lt_or_gt with n0 | p0 <;> rcases h₁.lt_or_gt with n1 | p1
    · exact (no_timelike_pos (neg_pos.mpr n0) (neg_pos.mpr n1)
        (selfAdjoint_twisted_neg hsa) hsq).elim
    · exact mul_neg_of_neg_of_pos n0 p1
    · exact mul_neg_of_pos_of_neg p0 n1
    · exact (no_timelike_pos p0 p1 hsa hsq).elim
  · exact exists_timelike_of_mul_neg g h₀ h₁

theorem exists_clifford_iff_of_ne_zero (g₀ g₁ : ℝ) (g : ℂ) (h₀ : g₀ ≠ 0) (h₁ : g₁ ≠ 0)
    (hg : g ≠ 0) : (∃ E, IsCliffordFor (twisted g₀ g₁ g) E) ↔ g₀ * g₁ < 0 := by
  constructor
  · rintro ⟨E, hsa, hsq, -⟩
    refine (exists_timelike_iff_of_ne_zero g₀ g₁ g h₀ h₁).mp ⟨E 3, hsa 3, ?_⟩
    rw [hsq 3, eta_three, neg_smul, one_smul]
  · intro h
    rcases h₀.lt_or_gt with n0 | p0 <;> rcases h₁.lt_or_gt with n1 | p1
    · exact absurd h (not_lt.mpr (mul_pos_of_neg_of_neg n0 n1).le)
    · exact exists_clifford_of_neg_pos n0 p1 hg
    · exact exists_clifford_of_pos_neg p0 n1 hg
    · exact absurd h (not_lt.mpr (mul_pos p0 p1).le)

/-- The two model cases side by side: `twisted 1 (-1) 1` has a Clifford set, and `twisted 1 1 1`
has no self-adjoint square root of `-1`. -/
theorem control : (∃ E, IsCliffordFor (twisted 1 (-1) 1) E) ∧
    ¬ ∃ E, IsSelfAdjointFor (twisted 1 1 1) E ∧ E * E = -1 := by
  refine ⟨⟨canE, canE_clifford⟩, ?_⟩
  rintro ⟨E, hsa, hsq⟩
  exact no_timelike_pos (g₀ := 1) (g₁ := 1) one_pos one_pos hsa hsq

theorem quartic_tick_clifford_of_ne_zero {r₀ r₁ : ℝ} (h₀ : r₀ ^ 4 = r₀ + 1) (h₁ : r₁ ^ 4 = r₁ + 1)
    (hne : r₀ ≠ r₁) {g : ℂ} (hg : g ≠ 0) : ∃ E, IsCliffordFor (twisted r₀ r₁ g) E := by
  have h := quartic_roots_mul_neg h₀ h₁ hne
  exact (exists_clifford_iff_of_ne_zero r₀ r₁ g (left_ne_zero_of_mul h.ne)
    (right_ne_zero_of_mul h.ne) hg).mpr h

theorem not_clifford_untwisted_aux : ¬ ∃ E, IsCliffordFor (twisted 1 1 1) E := by
  intro h
  have h' := (exists_clifford_iff_of_ne_zero 1 1 1 one_ne_zero one_ne_zero one_ne_zero).mp h
  norm_num at h'

theorem torus_clifford_iff_of_det_ne_zero {G : Matrix (Fin 4) (Fin 4) ℂ} (hG : Gᴴ = G)
    (hdet : G.det ≠ 0) :
    ((∀ x, (D x)ᴴ * G = G * D x) ∧ ∃ E, IsCliffordFor G E) ↔
      ∃ g₀ g₁ : ℝ, ∃ g : ℂ, G = twisted g₀ g₁ g ∧ g ≠ 0 ∧ g₀ * g₁ < 0 := by
  constructor
  · rintro ⟨hcomm, E, hE⟩
    obtain ⟨g₀, g₁, g, rfl⟩ :=
      (isTwisted_iff_exists_twisted_aux hG).mp ((torus_comm_iff_aux G).mp hcomm)
    have hg0 : g₀ ≠ 0 := by
      rintro rfl
      exact hdet (Matrix.det_eq_zero_of_row_eq_zero 0
        (fun j => by fin_cases j <;> simp [twisted]))
    have hg1 : g₁ ≠ 0 := by
      rintro rfl
      exact hdet (Matrix.det_eq_zero_of_row_eq_zero 1
        (fun j => by fin_cases j <;> simp [twisted]))
    have hg : g ≠ 0 := by
      rintro rfl
      exact hdet (Matrix.det_eq_zero_of_row_eq_zero 2
        (fun j => by fin_cases j <;> simp [twisted]))
    exact ⟨g₀, g₁, g, rfl, hg, (exists_clifford_iff_of_ne_zero g₀ g₁ g hg0 hg1 hg).mp ⟨E, hE⟩⟩
  · rintro ⟨g₀, g₁, g, rfl, hg, hlt⟩
    exact ⟨(torus_comm_iff_aux _).mpr (twisted_isTwisted g₀ g₁ g),
      (exists_clifford_iff_of_ne_zero g₀ g₁ g (left_ne_zero_of_mul hlt.ne)
        (right_ne_zero_of_mul hlt.ne) hg).mpr hlt⟩

end

end TwistedClifford
