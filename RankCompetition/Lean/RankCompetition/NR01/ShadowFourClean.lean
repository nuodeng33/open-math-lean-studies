module

public import RankCompetition.NR01.ShadowRear

/-!
# A conflict among four consecutive visible stars
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Cubic

open Gon

variable {n : ℕ}

open Slice

namespace Restricted

variable {r d : ℕ} [NeZero n] (F : Restricted n r d) {i j a b x y : Fin n} {s t : Fin r}


/-- Two consecutive columns and the two rows immediately following them
cannot all have their entire stars selected. -/
theorem four_clean (hn : 35 ≤ n) (hs : 2*(d+1) < n) (ht : 2*(r+1-d+1) < n)
    (hw : F.PairWide) (hw' : F.dual.PairWide)
    (hx : i ∉ F.X) (hx' : i+1 ∉ F.X) (hy : i ∉ F.Y) (hy' : i+1 ∉ F.Y) : False := by
  have hP := F.edge_turn hw hx hx'
  have hD := F.dual.edge_turn hw' (e := i) hy hy'
  have hnD : ¬ F.dual.Turn i := by
    intro h
    exact hP.elim (fun g => F.isolated_turn hn g h)
      (fun g => F.dual.isolated_turn hn h (F.turn_back g))
  have hD' := hD.resolve_left hnD
  have hnP : ¬ F.Turn (i+1) := fun h => F.isolated_turn hn h hD'
  obtain ⟨U,hu⟩ := hP.resolve_right hnP
  obtain ⟨V,hv⟩ := hD'
  obtain ⟨p,hup,hp,_,_⟩ := F.mark hu
  have hpu : p ∈ U := by rw [hup];simp
  have hg := F.rear_gain hn hs hx hx' hy' hnP hu hp hpu
  have hsub := (F.B_left (i+1)).trans (F.mem_block.mp hu.2.2.2)
  rw [hup] at hsub
  have hpb : p ∈ F.B (i+1) := by
    by_contra h'
    have he : F.B (i+1) ⊆ F.A i :=
      fun _ h => (mem_insert.mp (hsub h)).resolve_left (fun e => h' (e ▸ h))
    exact (F.contact.mp he).elim (cyclic_step F.size i).1 (cyclic_step F.size i).2
  have hnv : p ∉ F.dual.A (i+1) := by rw [F.duoff,mem_compl,not_not];exact hpb
  have hpv : p ∈ V := by
    have h0 := hv.2.1
    rw [add_sub_cancel_right] at h0
    apply F.dual.mem_block.mp h0
    rw [F.duoff,mem_compl]
    exact fun e => hp (F.B_left _ e)
  have ha : i-1 ∉ F.dual.Y := by
    intro he
    obtain ⟨j,hj,hj'⟩ := mem_image.mp he
    exact hx ((sub_left_inj.mp hj') ▸ hj)
  exact F.gain_conflict hg (F.dual.front_gain hn ht hy hy' ha hnD hv hnv hpv) hsub

theorem four_bound (hn : 35 ≤ n) (hs : 2*(d+1) < n) (ht : 2*(r+1-d+1) < n)
    (hw : F.PairWide) (hw' : F.dual.PairWide) : n ≤ 2 * (F.X.card + F.Y.card) := by
  let D := F.X ∪ F.Y
  have hsub : (univ : Finset (Fin n)) ⊆ D ∪ D.image (· - 1) := by
    intro i _
    by_contra h
    have hc : i ∉ D := fun he => h (mem_union_left _ he)
    have hc' : i+1 ∉ D := fun he => h
      (mem_union_right _ (mem_image.mpr ⟨_,he,add_sub_cancel_right _ _⟩))
    exact F.four_clean hn hs ht hw hw' (i := i)
      (fun h => hc (mem_union_left _ h)) (fun h => hc' (mem_union_left _ h))
      (fun h => hc (mem_union_right _ h)) (fun h => hc' (mem_union_right _ h))
  have hcard := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_univ,Fintype.card_fin] at hcard
  have hD : D.card ≤ F.X.card + F.Y.card := card_union_le _ _
  rw [two_mul]
  exact hcard.trans (Nat.add_le_add hD (card_image_le.trans hD))
end Restricted

end RankCompetition.NR01.Odd.Cubic
