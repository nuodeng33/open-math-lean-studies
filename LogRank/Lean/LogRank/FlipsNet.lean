module

public import LogRank.FlipsBlock

/-! A finite hitting set from the trace count on small samples.
No count of the full domain occurs in the size requirement. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Flips

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture
variable {X Y Z I : Type} {a b d h k m n r s t : ℕ}


variable [Fintype Y] [Nonempty Y] [Fintype I]

def cut (S : Finset Y) (A : I → Finset Y) := univ.image fun i => S ∩ A i

omit [Fintype Y] [Nonempty Y] in
theorem size (p : Row (Row Y (2*s)) (2*n)) :
    let T := univ.biUnion fun j => univ.image (p j)
    T.card ≤ 2*n*(2*s) := by
  dsimp only
  apply le_trans (card_biUnion_le_card_mul _ _ (2*s) fun i _ =>
    card_image_le.trans (by simp)) _
  rw [card_univ,Fintype.card_fin]

omit [Nonempty Y] in
theorem record (A : I → Finset Y) (p : Row (Row Y (2*s)) (2*n)) :
    (tags (meet s ∘ A) p).card ≤
      (cut (univ.biUnion fun j => univ.image (p j)) A).card := by
  let T := univ.biUnion fun j => univ.image (p j)
  let F (B : Finset Y) := view p (meet s B)
  refine le_trans ?_ (card_image_le (s := cut T A) (f := F))
  apply card_le_card
  intro b hb
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
  refine mem_image.mpr ⟨_,mem_image_of_mem (fun j => T ∩ A j) hi,?_⟩
  funext j
  have hmem (l) : p j l ∈ T :=
    mem_biUnion.mpr ⟨j,mem_univ _,mem_image_of_mem _ (mem_univ _)⟩
  simp [F,view,meet,hmem]

theorem net (hs : 0 < s) (A : I → Finset Y)
    (h : ∀ S : Finset Y, S.card ≤ 2*n*(2*s) → (cut S A).card ≤ m) (hm : m < 2^n) :
    ∃ T : Finset Y, T.card ≤ 2*n*(2*s) ∧
      ∀ i, Fintype.card Y ≤ s*(A i).card → ∃ j ∈ T, j ∈ A i := by
  obtain ⟨p,hp⟩ := sample (B := meet s ∘ A) (fun p => (record A p).trans (h _ (size p))) hm
  refine ⟨_,size p,fun i hi => ?_⟩
  obtain ⟨j,hj⟩ := hp i (dense hs _ hi)
  obtain ⟨l,hl⟩ := (mem_filter.mp hj).2
  exact ⟨_,mem_biUnion.mpr ⟨j,mem_univ _,mem_image_of_mem _ (mem_univ l)⟩,hl⟩

end LogRank.Flips
