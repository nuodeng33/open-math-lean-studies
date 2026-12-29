module

public import LogRank.TallyTrace

/-! Encode sampled labels by their addresses. A selected label uses at most one random letter. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tally

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}


/-- Each sampled list contains fixed labels and one label read from
each letter. The two sides may read different parts of the same letter. -/
structure Deck (Z X : Type) (m h : ℕ) where
  base : Finset X
  read : Z → X
  room : base.card + m ≤ 2^h

namespace Deck

variable (D : Deck Z X m h)

abbrev Addr := ↥D.base ⊕ Fin m

def readAt (w : Fin m → Z) : D.Addr → X := Sum.elim Subtype.val (D.read ∘ w)

def labels (w : Fin m → Z) := univ.image (D.readAt w)

theorem addresses : Fintype.card D.Addr ≤ 2^h := by
  unfold Addr
  rw [Fintype.card_sum,Fintype.card_coe,Fintype.card_fin]
  exact D.room

theorem short (w : Fin m → Z) : (D.labels w).card ≤ 2^h :=
  card_image_le.trans (by rw [card_univ]; exact D.addresses)

theorem base_sub (w : Fin m → Z) : D.base ⊆ D.labels w :=
  fun x hx => mem_image.mpr ⟨.inl ⟨x,hx⟩,mem_univ _,rfl⟩

theorem pos_mem (w : Fin m → Z) (i : Fin m) : D.read (w i) ∈ D.labels w :=
  mem_image.mpr ⟨.inr i,mem_univ _,rfl⟩

theorem record (w : Fin m → Z) (H : Finset X)
    (hu : H ⊆ D.labels w) (hk : H.card = k) :
    ∃ a : Fin k → D.Addr, univ.image (D.readAt w ∘ a) = H := by
  let g := (Fintype.equivFinOfCardEq ((Fintype.card_coe H).trans hk)).symm
  have hx (i : Fin k) : ∃ j, D.readAt w j = (g i).val := by
    obtain ⟨j,_,hj⟩ := mem_image.mp (hu (g i).property)
    exact ⟨j,hj⟩
  choose a ha using hx
  refine ⟨a,Subset.antisymm ?_ ?_⟩
  · intro x h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    rw [Function.comp_apply,ha]
    exact (g i).property
  · intro x h
    obtain ⟨i,hi⟩ := g.surjective ⟨x,h⟩
    exact mem_image.mpr ⟨i,mem_univ _,(ha i).trans (congrArg Subtype.val hi)⟩

def slot : D.Addr → Finset (Fin m) := Sum.elim (fun _ => ∅) (fun i => {i})

def slots (a : Fin k → D.Addr) := univ.biUnion (fun i => D.slot (a i))

theorem slots_le (a : Fin k → D.Addr) : (D.slots a).card ≤ k := by
  have hu (j : D.Addr) : (D.slot j).card ≤ 1 := by cases j <;> simp [slot]
  simpa [slots] using card_biUnion_le_card_mul univ (fun i => D.slot (a i)) 1
    (fun i _ => hu (a i))

theorem same (a : Fin k → D.Addr) (x y : Fin m → Z)
    (he : ∀ j ∈ D.slots a, x j = y j) :
    D.readAt x ∘ a = D.readAt y ∘ a := by
  funext i
  simp only [Function.comp_apply]
  cases hi : a i with
  | inl u => rfl
  | inr j =>
    exact congrArg D.read (he j (mem_biUnion.mpr ⟨i,mem_univ _,by simp [hi,slot]⟩))

end Deck

end LogRank.Tally
