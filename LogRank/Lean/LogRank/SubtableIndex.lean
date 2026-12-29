module

public import LogRank.SubtableHull

/-! Every leaf closure is determined by at most the rank plus one of its sample coordinates. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Subtable

open Finset Matrix LogRankConjecture Relay
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {f : X → Y → Bool} {l : Fin m → X} {e : Fin m → Y}
    {S T : Finset (Fin m)} {a : Bool}

abbrev Index (m d : ℕ) := Fin d → Option (Fin m)

def uses (z : Index m d) := univ.filter fun i => some i ∈ univ.image z

theorem reads (z : Index m d) {i : Fin m} : i ∈ uses z ↔ ∃ j, z j = some i := by
  simp [uses]

theorem at_most (z : Index m d) : (uses z).card ≤ d := by
  have hh : # (uses z) ≤ # (univ.image z) :=
    card_le_card_of_injOn some (fun _ h => (mem_filter.mp h).2)
      (fun _ _ _ _ h => Option.some.inj h)
  simpa only [card_univ,Fintype.card_fin] using hh.trans card_image_le

theorem encode {j : ℕ} (p : Fin j → S) (hd : j ≤ d) :
    ∃ z : Index m d, ∀ i, i ∈ uses z ↔ ∃ k, (p k).val = i := by
  let z : Index m d := fun t => if h : t.val < j then some (p ⟨t.val,h⟩).val else none
  refine ⟨z,fun i => ?_⟩
  rw [reads]
  constructor
  · rintro ⟨k,h⟩
    dsimp only [z] at h
    split_ifs at h with hk
    · exact ⟨_,Option.some.inj h⟩
  · rintro ⟨k,rfl⟩
    exact ⟨⟨k.val,k.isLt.trans_le hd⟩,by simp [z,k.isLt]⟩

theorem determined [Fintype X] [Fintype Y] (h : (commMatrix f).rank+1 ≤ d)
    (a : Bool) (l : Fin m → X) (S : Finset (Fin m)) :
    ∃ z : Index m d, hull f a l (uses z) = hull f a l S := by
  let M := mask l f a S
  obtain ⟨p,_,hp⟩ := code_columns M
  obtain ⟨z,hz⟩ := encode p ((mask_rank l f a S).trans h)
  refine ⟨z,?_⟩
  ext x
  rw [mem_hull,mem_hull]
  constructor
  · intro ha y hy
    apply ha y
    intro i hi
    obtain ⟨k,rfl⟩ := (hz _).mp hi
    exact hy _ (p k).property
  intro ha y hy
  apply ha y
  intro i hi
  obtain ⟨L,hL⟩ := Scores.column_read M p hp ⟨i,hi⟩
  have he : (fun k => M y (p k)) = 0 := by
    funext j
    exact (zero_mask l f a (p j) y).mpr (hy _ ((hz _).mpr ⟨j,rfl⟩))
  apply (zero_mask l f a (⟨i,hi⟩ : S) y).mp
  change M y ⟨i,hi⟩ = 0
  rw [← hL,he,map_zero]

end LogRank.Subtable
