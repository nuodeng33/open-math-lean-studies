module

public import LogRank.PhaseGramClosed

/-! Simultaneous finite decompositions obtained by conjugating the second factors. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PhaseGram

open Matrix Finset

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem Separable.finite_bound {A : CellMatrix X Y} (h : Separable A) :
    ∃ (J : Type) (_ : Fintype J) (w : J → ℝ) (u : J → X → ℂ) (v : J → Y → ℂ),
      Fintype.card J ≤ Module.finrank ℝ (CellMatrix X Y) + 1 ∧
      (∀ i, 0 ≤ w i) ∧ (∀ i, ‖u i‖ ≤ 1) ∧ (∀ i, ‖v i‖ ≤ 1) ∧
      A = ∑ i, w i • atom (u i) (v i) ∧
      PhaseGram.transposeSecond A = ∑ i, w i • atom (u i) (star (v i)) := by
  obtain ⟨J, _, z, w, hz, hi, hw, _, he⟩ :=
    eq_pos_convex_span_of_mem_convexHull h.in_hull
  have hm : 0 < 1 + mass A := add_pos_of_pos_of_nonneg zero_lt_one h.mass_nonneg
  have hh (i : J) : ∃ (u : X → ℂ) (v : Y → ℂ), ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧ atom u v = z i := by
    obtain ⟨p, hp, hq⟩ := hz (Set.mem_range_self i)
    exact ⟨p.1, p.2, by simpa using hp.1, by simpa using hp.2, hq⟩
  choose u v hu hv heq using hh
  let c : J → ℝ := fun i => (1 + mass A) * w i
  have ha : A = ∑ i, c i • atom (u i) (v i) := by
    simp only [c, mul_smul, heq, ← smul_sum, he, smul_inv_smul₀ hm.ne']
  refine ⟨J, inferInstance, c, u, v, ?_, fun i => mul_nonneg hm.le (hw i).le, hu, hv, ha, ?_⟩
  · exact hi.card_le_finrank_succ.trans
      (Nat.succ_le_succ (vectorSpan ℝ (Set.range z)).finrank_le)
  · rw [ha]
    ext i j
    simp only [PhaseGram.transposeSecond, Matrix.of_apply, Matrix.sum_apply,
      Matrix.smul_apply, atom, Pi.star_apply, star_mul, star_star]
    exact sum_congr rfl fun _ _ => by congr 1; ring

end LogRank.PhaseGram
