import PlaneLoop
import PlaneUpper

/-! Sharp two-budget threshold. n is charged at the last slice only.
The lower bound permits arbitrary earlier finite menus and collisions. -/
noncomputable section
open scoped unitInterval Classical
namespace DoublePlane

theorem exact_cost {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (n : ℕ) :
    Serves s t n ↔ 1 ≤ n ∧ (s < 3/5 → t < 1 → 3 ≤ n) := by
  constructor
  · intro h
    refine ⟨?_, fun hb ht => lower hst hb ht h⟩
    obtain ⟨A, _, _, hne, _, hn⟩ := h
    exact le_trans (Finset.card_pos.mpr (hne (pole,1))) (hn pole)
  · rintro ⟨hn,h⟩
    rcases lt_or_ge s (3/5) with hb|hb
    · rcases lt_or_ge t 1 with ht|ht
      · exact full_choice hs hst (Or.inl (h hb ht))
      · exact full_choice hs hst (Or.inr ⟨ht,hn⟩)
    · exact one_choice hb hst hn

theorem carry (n : ℕ) : Serves 0 (4/5) n ↔ 3 ≤ n := by
  rw [exact_cost (by norm_num) (by norm_num)]
  norm_num
  omega

theorem reset (n : ℕ) : Serves (4/5) (4/5) n ↔ 1 ≤ n := by
  rw [exact_cost (by norm_num) le_rfl]
  norm_num

theorem at_saddle (n : ℕ) : Serves (3/5) (3/5) n ↔ 1 ≤ n := by
  rw [exact_cost (by norm_num) le_rfl]
  simp

theorem at_merge (n : ℕ) : Serves 0 1 n ↔ 1 ≤ n := by
  rw [exact_cost (by norm_num) (by norm_num)]
  simp

end DoublePlane
