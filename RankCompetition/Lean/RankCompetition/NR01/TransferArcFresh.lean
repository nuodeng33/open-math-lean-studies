module

public import RankCompetition.NR01.TransferArcAverage
public import RankCompetition.NR01.TransferArcPosition

/-! A nonsingleton cell at odd order uses some contribution
whose value is absent from the entire slack matrix. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer.Arc

variable {n r : ℕ} {i j : Fin n}

lemma strength_order (hn : 3 ≤ n) {a b : ℝ}
    (h : cos (theta n) - cos a < cos (theta n) - cos b) :
    gain n b < gain n a := by
  unfold gain
  apply div_lt_div_of_pos_right _ (mul_pos (by norm_num) (Odd.Gon.cos_pos hn))
  linarith

theorem fresh (ho : Odd n) (hn : 3 ≤ n)
    {U : Fin n → Fin r → ℝ} {V : Fin r → Fin n → ℝ}
    (hu : ∀ i k, 0 ≤ U i k) (hv : ∀ k j, 0 ≤ V k j)
    (he : ∀ i j, slack n i j = ∑ k, U i k * V k j)
    (hp : 0 < slack n i j) (hl : ∀ k, U i k*V k j < slack n i j) :
    ∃ k, 0 < U i k*V k j ∧ ∀ a b, U i k*V k j ≠ slack n a b := by
  have hh := ratio.entry ho hn (raw_angle (i,j))
  obtain ⟨k,hk,hne⟩ := ratio.missing (f := fun k => U i k*V k j) ho hn
    (fun _ => mul_nonneg (hu _ _) (hv _ _)) hp (he _ _) hh
  refine ⟨k,hk,fun a b e => hne ?_⟩
  rw [e]
  refine ⟨_,strength_order hn ?_,ratio.entry ho hn (raw_angle (a,b))⟩
  rw [← raw_angle (a,b),← raw_angle (i,j)]
  exact e ▸ hl k

end RankCompetition.NR01.Transfer.Arc
