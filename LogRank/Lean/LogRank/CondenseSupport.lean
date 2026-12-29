module

public import LogRank.CondenseCount

/-! For a fixed rule the set of inspected positions does not depend on any letter of the paired sample. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Condense

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {f : X → Y → Bool} {w : Word X Y m} {K : Box X Y}
  {S T : Finset (Fin m)} {p : Rule X Y m}

open Subtable

def Uses (p : Rule X Y m) (d : ℕ) :=
  ∃ S : Finset (Fin m), S.card ≤ d ∧
    ∀ w v : Word X Y m, (∀ i ∈ S, w i = v i) → p w = p v

theorem congr_window {l l' : Fin m → X} (M : Matrix X Y ℝ) (R : Finset X) (C : Finset Y)
    (h : ∀ i ∈ S, l i = l' i) : window M R C l S = window M R C l' S := by
  have he : Pick l S = Pick l' S := funext fun i => h _ i.property
  ext x
  unfold window
  rw [mem_filter,mem_filter]
  unfold sectionRows
  rw [he]

theorem own (hp : p ∈ choices f m d) : Uses p (2*(d+1)) := by
  obtain ⟨⟨b,x,y⟩,_,rfl⟩ := mem_image.mp hp
  refine ⟨uses x ∪ uses y,(card_union_le _ _).trans ?_,fun w v h => ?_⟩
  · have hx := at_most x
    have hy := at_most y
    omega
  funext K
  exact Prod.ext
    (congr_window (l := xs w) (l' := xs v) _ _ _ (S := uses x)
      (fun i hi => congrArg Prod.fst (h i (mem_union_left _ hi))))
    (congr_window (l := ys w) (l' := ys v) _ _ _ (S := uses y)
      (fun i hi => congrArg Prod.snd (h i (mem_union_right _ hi))))

theorem supports (hp : p ∈ Condense.pool f m c d) : Uses p (cost c d) := by
  induction c generalizing p d with
  | zero =>
    rw [Condense.pool] at hp
    exact own hp
  | succ c ih =>
    rw [Condense.pool] at hp
    rw [cost]
    rcases mem_union.mp hp with h|h
    · obtain ⟨A,ha,he⟩ := own h
      exact ⟨A,ha.trans (Nat.le_add_right _ _),he⟩
    obtain ⟨⟨b,u,v,z⟩,hu,rfl⟩ := mem_image.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_product.mp hu).2
    obtain ⟨hv,hz⟩ := mem_product.mp hy
    obtain ⟨A,ha,hA⟩ := own hx
    obtain ⟨B,hb,hB⟩ := ih hv
    obtain ⟨C,hc,hC⟩ := ih hz
    refine ⟨A ∪ (B ∪ C),(card_union_le _ _).trans ?_,fun s t he => ?_⟩
    · have := card_union_le B C
      omega
    dsimp only at hA hB hC
    funext L
    change combine b (v s (u s L)) (z s (u s L)) = combine b (v t (u t L)) (z t (u t L))
    rw [hA s t (fun i hi => he i (mem_union_left _ hi)),
      hB s t (fun i hi => he i (mem_union_right _ (mem_union_left _ hi))),
      hC s t (fun i hi => he i (mem_union_right _ (mem_union_right _ hi)))]

end LogRank.Condense
