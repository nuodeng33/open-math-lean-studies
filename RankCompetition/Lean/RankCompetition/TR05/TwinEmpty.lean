module

public import RankCompetition.TR05.TwinTile
public import RankCompetition.TR05.TwinPlaces

/-!
Count the unused cells. The secondary square has exactly
as many cells as the overlap of the deleted primary rows and
primary columns. The resulting region has a common column.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Twin

open RankCompetition.TR05.Group
variable {A B C D I J L : Type}

variable [Fintype A] [Fintype B] [Fintype I]

namespace Side

variable (s : Side A I)

def left := (univ.image s.p)ᶜ
def right := univ.image s.q

omit [Fintype A] in
theorem count_p : (univ.image s.p).card = Fintype.card I := by
  rw [card_image_of_injective _ (fun _ _ => (s.pp _ _).mp),card_univ]

omit [Fintype A] in
theorem count_q : s.right.card = Fintype.card I := by
  rw [right,card_image_of_injective _ (fun _ _ => (s.qq _ _).mp),card_univ]

theorem count : s.left.card+Fintype.card I = Fintype.card A := by
  rw [← s.count_p,left,add_comm,card_add_card_compl]

theorem left_iff (x : A) : x ∈ s.left ↔ ∀ i, x ≠ s.p i := by
  simp [left,eq_comm]

theorem out_iff (x : A) : s.out x ↔ x ∈ s.left ∧ x ∉ s.right := by
  simp [left_iff,right,out,forall_and,eq_comm]

end Side

namespace Frame

variable (s : Frame A B I)

def region := (s.a.left ×ˢ s.b.left) \ (s.a.right ×ˢ s.b.right)

theorem mem_region (x : A) (y : B) : (x,y) ∈ s.region ↔ s.Free x y := by
  rw [region,Finset.mem_sdiff,Finset.mem_product,Finset.mem_product]
  simp only [Free,Side.out_iff,← Side.left_iff]
  tauto

theorem hub [Nonempty B] : ∃ z, Hub s.region z := by
  by_cases ho : ∃ z, s.b.out z
  · obtain ⟨z,hz⟩ := ho
    refine ⟨z,fun x y h => (s.mem_region x z).mpr ?_⟩
    exact ⟨((s.mem_region x y).mp h).1,fun i => (hz i).1,.inr hz⟩
  push Not at ho
  rcases s.region.eq_empty_or_nonempty with he|⟨⟨u,z⟩,hz⟩
  · exact ⟨Classical.arbitrary B,fun x y h => by simp [he] at h⟩
  refine ⟨z,fun x y h => (s.mem_region x z).mpr ?_⟩
  obtain ⟨ha,_,hb⟩ := (s.mem_region x y).mp h
  exact ⟨ha,((s.mem_region u z).mp hz).2.1,.inl (hb.resolve_right (ho y))⟩

theorem count :
    Fintype.card A * Fintype.card B ≤ s.region.card +
      Fintype.card I * (Fintype.card A + Fintype.card B) := by
  have ht := card_sdiff_add_card_inter (s.a.left ×ˢ s.b.left) (s.a.right ×ˢ s.b.right)
  have hl := card_le_card (inter_subset_right (s₁:=s.a.left ×ˢ s.b.left)
    (s₂:=s.a.right ×ˢ s.b.right))
  rw [card_product,s.a.count_q,s.b.count_q] at hl
  rw [card_product] at ht
  change s.region.card + _ = _ at ht
  rw [← s.a.count,← s.b.count]
  nlinarith only [hl,ht]

theorem pack [Nonempty B] [Fintype L]
    (h : 2 * Fintype.card L + Fintype.card I * (Fintype.card A + Fintype.card B) ≤
      Fintype.card A * Fintype.card B) : Nonempty (Tile L s.region) := by
  obtain ⟨z,hz⟩ := s.hub
  exact hz.tile (by have := s.count;omega)

end Frame

end RankCompetition.TR05.Twin
