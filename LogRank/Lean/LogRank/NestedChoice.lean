module

public import LogRank.NestedCopies

/-! Select a single list outside all three exceptional sets. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Nested

open Finset Matrix LogRankConjecture
open scoped Classical
open Tally
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {N a p u g s : ℕ}

variable [Fintype Z] {P : Source Z p a} {w : Fin (2^a) → Z}

structure Good (P : Source Z p a) (w : Fin (2^a) → Z) : Prop where
  depth : ¬ Short P w
  light : ¬ excess P w
  distinct : ∀ t i j, ¬ conflict P t i j w

theorem choose_list [Nonempty Z] (P : Source Z p a) (hp : p ≤ 2^a) :
    ∃ w, Good P w := by
  let S := cheap P ∪ crowded P ∪ copies P
  have hc : S.card < (univ : Words Z (2^a)).card := by
    have he : S.card ≤ (cheap P).card + (crowded P).card + (copies P).card :=
      (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    have h₁ := short_rare P
    have h₂ := crowded_rare P
    have h₃ := copies_rare P hp
    rw [card_univ,Fintype.card_fun,Fintype.card_fin]
    omega
  obtain ⟨w,_,hw⟩ := exists_mem_notMem_of_card_lt_card hc
  exact ⟨w,fun h => hw (mem_union_left _ (mem_union_left _
    (mem_filter.mpr ⟨mem_univ _,h⟩))),fun h => hw (mem_union_left _ (mem_union_right _
    (mem_filter.mpr ⟨mem_univ _,h⟩))),fun t i j h => hw (mem_union_right _
    (mem_filter.mpr ⟨mem_univ _,(t,i,j),h⟩))⟩

theorem Good.full (h : Good P w) (q : Shape a p n r m)
    (e : Fin m ↪ Fin (2^a)) :
    detCommComplexity (sample P q.low (w ∘ e)) = n+1 := by
  refine le_antisymm ((computes_row_count _ ((Fintype.card_range_le _).trans ?_)).cost_le)
    (Nat.succ_le_of_lt (lt_of_not_ge (fun ht => h.depth
      ⟨n,r,m,q,e,(computes_iff _).mpr ht⟩)))
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
  exact q.size

theorem Good.narrow (h : Good P w) {A : Finset (Fin (2^a))}
    (ha : ∀ x ∈ A, ∀ y ∈ A, incidence P.L P.B (w x) (w y) = false) :
    A.card ≤ limit p a := by
  let K := univ.filter fun i => ∃ x ∈ A, i ∈ P.L (w x)
  have hv (x) (hx : x ∈ A) : w x ∈ across P K := by
    refine mem_filter.mpr ⟨mem_univ _,fun i hi => mem_filter.mpr
      ⟨mem_univ _,x,hx,hi⟩,fun i hi ht => ?_⟩
    obtain ⟨y,hy,hj⟩ := (mem_filter.mp ht).2
    have hh := (P.one.accept _ _).mpr ⟨i,hj,hi⟩
    rw [ha y hy x hx] at hh
    contradiction
  by_contra! hn
  let e := (Fin.castLEEmb hn).trans A.equivFin.symm.toEmbedding
  exact h.light ⟨K,e.trans (Function.Embedding.subtype _),fun i => hv _ (e i).property⟩

end LogRank.Nested
