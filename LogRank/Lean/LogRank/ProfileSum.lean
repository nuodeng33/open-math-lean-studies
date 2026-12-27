module

public import LogRank.PartialProfiles

/-! The numbers of shattered sets on the two sides sum to at most
the number in the original family. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Profile

open Finset
variable {X : Type} {m d n : ℕ} {S T : Finset X}
    {P : X → Fin m → Bool → Prop} {i : Fin m} {D : Finset (Fin m)}

theorem split_count (h : Consistent P) (S : Finset X) (i : Fin m) :
    (family P (part P S i false)).card + (family P (part P S i true)).card ≤
      (family P S).card := by
  let A := family P (part P S i false)
  let B := family P (part P S i true)
  have hm {D} (hd : D ∈ A ∪ B) : i ∉ D :=
    (mem_union.mp hd).elim (fun hh => missing h hh) (fun hh => missing h hh)
  have he : (A ∩ B).card ≤ (family P S \ (A ∪ B)).card := by
    apply card_le_card_of_injOn (fun D => insert i D)
    · intro D hd
      obtain ⟨ha,hb⟩ := mem_inter.mp hd
      exact mem_sdiff.mpr ⟨extend ha hb,fun hh => hm hh (mem_insert_self _ _)⟩
    intro D hd E hE hh
    have hl : i ∉ D := missing h (mem_inter.mp hd).1
    have hr : i ∉ E := missing h (mem_inter.mp hE).1
    have hx := congrArg (fun T : Finset (Fin m) => T.erase i) hh
    simpa only [erase_insert hl,erase_insert hr] using hx
  have hs : A ∪ B ⊆ family P S := union_subset (part_le _ _ _ _) (part_le _ _ _ _)
  have ht := card_le_card hs
  rw [card_sdiff_of_subset hs] at he
  change A.card+B.card ≤ _
  rw [← card_union_add_card_inter A B]
  omega

theorem choose_side (h : Consistent P) (S : Finset X) (i : Fin m) :
    ∃ b, 2*(family P (part P S i b)).card ≤ (family P S).card := by
  have := split_count h S i
  by_cases hs : 2*(family P (part P S i false)).card ≤ (family P S).card
  · exact ⟨false,hs⟩
  exact ⟨true,by omega⟩

theorem same_side {x y : X} (v : Fin m → Bool) (hx : ∀ i, ¬ P x i (v i))
    (hy : ∀ i, ¬ P y i (v i)) : Compatible P x y := by
  intro i b c hb hc
  have hu : b ≠ v i := fun he => hx i (he ▸ hb)
  have hv : c ≠ v i := fun he => hy i (he ▸ hc)
  cases b <;> cases c <;> cases ht : v i <;> simp_all

end LogRank.Profile
