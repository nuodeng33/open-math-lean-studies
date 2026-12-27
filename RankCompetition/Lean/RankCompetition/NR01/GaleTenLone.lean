module

public import RankCompetition.NR01.GaleTenBasic

/-!
# The unpaired source of a partially marked triangle
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Ten

open Slice Gon

namespace Scene

open Forty RankCompetition.NR01.Transfer

variable (C : Scene 40) {P : C.Cell} {i j k l r t m : Label} {I : Face} {a b : Fin 40}

theorem triple_eq (ht : P.L.card = 3) (hi : i ∈ P.L) (hj : j ∈ P.L)
    (hl : l ∈ P.L) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    P.L = {i,j,l} := by
  have hs : ({i,j,l} : Face) ⊆ P.L :=
    insert_subset hi (insert_subset hj (singleton_subset_iff.mpr hl))
  exact (eq_of_subset_of_card_le hs (by rw [ht];exact (card_eq_three.mpr
    ⟨_,_,_,hij,hil,hjl,rfl⟩ : ({i,j,l} : Face).card = 3).ge)).symm

theorem joined_star (ht : P.L.card = 3) (hi : i ∈ P.L) (hj : j ∈ P.L) (hl : l ∈ P.L)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (ha : nextTo (C.src P i) (C.src P j)) (hb : nextTo (C.src P i) (C.src P l)) :
    C.Joined P := by
  have he := C.triple_eq ht hi hj hl hij hil hjl
  intro f hf
  have hub (a : Fin 40) (ha' : a ∈ C.indices P) : f (C.src P i) ↔ f a := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha'
    rw [he,mem_insert,mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl
    · rfl
    · exact hf _ (C.inside hi) _ (C.inside hj) ha
    exact hf _ (C.inside hi) _ (C.inside hl) hb
  exact fun _ hu _ hv => (hub _ hu).symm.trans (hub _ hv)

theorem only_contact (h : C.Ready P) (hi : i ∈ P.L) (hf : C.FullAt P i)
    (ht : P.L.card = 3) (hn : ¬C.Joined P) :
    ∃ j ∈ P.L, nextTo (C.src P i) (C.src P j) := by
  obtain ⟨j,hj,l,hl,hs⟩ := C.contact_three h hi hf ht
  by_cases e : i = j
  · exact ⟨l,hl,e.symm ▸ hs⟩
  by_cases f : i = l
  · exact ⟨j,hj,Or.symm (f.symm ▸ hs)⟩
  apply False.elim
  apply hn
  apply C.expanding_joined h hi hf
  intro k hk w hw
  exact C.contact_mass h (I:=P.L.erase i)
    ⟨j,mem_erase.mpr ⟨Ne.symm e,hj⟩,l,mem_erase.mpr ⟨Ne.symm f,hl⟩,hs⟩
    (erase_subset _ _) hk
    (fun _ h => hf _ (mem_erase.mp h).2 (mem_erase.mp h).1.symm k hk) hw

theorem lone (h : C.Ready P) (hi : i ∈ P.L) (hf : C.FullAt P i)
    (ht : P.L.card = 3) (hn : ¬C.Joined P) :
    ∃ j ∈ P.L, ∃ l ∈ P.L, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ nextTo (C.src P i) (C.src P j) ∧
      (∀ r ∈ P.L, ¬nextTo (C.src P l) (C.src P r)) := by
  obtain ⟨j,hj,he⟩ := C.only_contact h hi hf ht hn
  have hij : i ≠ j := fun e => (C.side_ends he).choose_spec.2.2.1 (congrArg (C.src P) e)
  obtain ⟨l,hl,hne⟩ := exists_mem_notMem_of_card_lt_card (s:=({i,j}:Face)) (t:=P.L)
    (by rw [ht,card_insert_of_notMem (by simp [hij]),card_singleton];decide)
  simp only [mem_insert,mem_singleton,not_or] at hne
  have hil := Ne.symm hne.1
  have hjl := Ne.symm hne.2
  refine ⟨j,hj,l,hl,hij,hil,hjl,he,?_⟩
  intro r hr hd
  rw [C.triple_eq ht hi hj hl hij hil hjl,mem_insert,mem_insert,mem_singleton] at hr
  rcases hr with rfl|rfl|rfl
  · exact hn (C.joined_star ht hi hj hl hij hil hjl he (Or.symm hd))
  · exact hn (C.joined_star ht hj hi hl hij.symm hjl hil (Or.symm he) (Or.symm hd))
  exact (C.side_ends hd).choose_spec.2.2.1 rfl

theorem complete_other (h : C.Ready P) (hi : i ∈ P.L) (hf : C.FullAt P i)
    (hk : k ∈ P.T) (hu : ¬C.Complete P k) (hm : m ∈ P.T) (he : k ≠ m) :
    C.Complete P m := by
  have hl : C.out P i k ∉ C.marked := by
    intro hv
    apply hu
    intro j hj
    by_cases e : i = j
    · exact e ▸ hv
    exact hf j hj e k hk
  intro j hj
  by_cases e : i = j
  · subst j
    by_contra hn
    have hx : C.out P i k ∈ C.lost (P.v i) :=
      mem_sdiff.mpr ⟨mem_neighbors.mpr (C.edge (C.initial hi hk)),hl⟩
    have hy : C.out P i m ∈ C.lost (P.v i) :=
      mem_sdiff.mpr ⟨mem_neighbors.mpr (C.edge (C.initial hi hm)),hn⟩
    exact he (C.pivot_inj (C.initial hi hk) (C.initial hi hm)
      (card_le_one_iff.mp (h _ hi).2.2 hx hy))
  exact hf j hj e m hm

theorem complete_from_first (h : C.Ready P) (hi : i ∈ P.L) (hj : j ∈ P.L) (hl : l ∈ P.L)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (hf : C.FullAt P i) (hn : ¬C.Joined P)
    (he : nextTo (C.src P i) (C.src P j))
    (hk : k ∈ P.T) (ha : C.Emits P i k a) : C.Complete P k := by
  by_contra huv
  apply hn
  apply C.expanding_joined h hi hf
  intro m hm w hw
  by_cases e : k = m
  · subst m
    have hj' := hf _ hj hij k hk
    have hl' := hf _ hl hil k hk
    have hne : a ≠ C.dst P j k := by
      rintro rfl
      exact C.no_same h hi hj hk hw ha (C.launch h hj hk hj') hl (C.launch h hl hk hl')
        (C.dst_ne hj hl hk hjl hj' hl') hij
    exact C.expansion h hi hj hk hw ha (C.launch h hj hk hj') hne he
  exact C.contact_mass h (I:=P.L) ⟨i,hi,j,hj,he⟩ (Subset.refl _)
    hm (C.complete_other h hi hf hk huv hm e) hw

theorem launch_chart (h : C.Ready P) (D : Chart) (hi : i ∈ P.L)
    (ha : nextTo (D (C.src P i)) a) (he : ∀ j ∈ P.L, D (C.src P j) ≠ a) :
    ∃ k ∈ P.T, ∃ b, C.Emits P i k b ∧ D b = a ∧ b ∉ C.indices P := by
  obtain ⟨b,rfl⟩ := D.surj a
  have ho : b ∉ C.indices P := by
    intro hu
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
    exact he j hj rfl
  obtain ⟨k,hk,hg⟩ := C.leaves h hi ((D.side _ _).mp ha) ho
  exact ⟨k,hk,b,hg,rfl,ho⟩

end Scene

end RankCompetition.NR01.Odd.Ten
