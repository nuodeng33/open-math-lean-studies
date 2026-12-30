module

public import LogRank.AsymBitsCode
public import LogRank.TurnsBlocks
public import LogRank.RankDrop

/-! Through a monochromatic rectangle, one of the full strips has
rank at most half the original rank rounded up. One common direction
works for every nonempty subset of its sending domain. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Asym

open Finset LogRankConjecture
open scoped Classical
variable {X Y I : Type} {a b c d t k h q r B : ℕ} {f : X → Y → Bool}

variable [Fintype X] [Fintype Y]

def Narrow (f : X → Y → Bool) (a q : ℕ) : Prop :=
  ∀ S : Finset X, S.Nonempty → ∃ A : Finset X, A ⊆ S ∧ A.Nonempty ∧
    S.card ≤ 2^a*A.card ∧ (commMatrix (fun (i : ↥A) y => f i y)).rank ≤ q

omit [Fintype X] in
private theorem pair (h : Blocks b B r) (hr : (commMatrix f).rank ≤ r)
    (S : Finset X) (T : Finset Y) (hs : S.Nonempty) (ht : T.Nonempty) :
    ∃ (A : Finset X) (C : Finset Y), A ⊆ S ∧ C ⊆ T ∧
      S.card ≤ 2^b*A.card ∧ T.card ≤ 2^B*C.card ∧
      ∃ w, ∀ x ∈ A, ∀ y ∈ C, f x y = w := by
  let _ := hs.to_subtype
  let _ := ht.to_subtype
  let l := Function.Embedding.subtype (fun x => x ∈ S)
  let e := Function.Embedding.subtype (fun y => y ∈ T)
  obtain ⟨U,V,w,hU,hV,hw⟩ := h (fun i j => f (l i) (e j))
    ((Matrix.rank_submatrix_le (commMatrix f) l e).trans hr)
  rw [Fintype.card_coe] at hU hV
  refine ⟨U.map l,V.map e,?_,?_,by rwa [card_map],by rwa [card_map],w,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact i.property
  · intro y hy
    obtain ⟨j,_,rfl⟩ := mem_map.mp hy
    exact j.property
  intro x hx y hy
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hy
  exact hw _ hi _ hj

theorem Blocks.direction (h : Blocks b B r) (hr : (commMatrix f).rank ≤ r)
    (hq : ((commMatrix f).rank+1)/2 ≤ q) :
    Narrow f b q ∨ Narrow (Function.swap f) B q := by
  by_cases ha : Narrow f b q
  · exact Or.inl ha
  unfold Narrow at ha
  push Not at ha
  obtain ⟨S,hs,hbad⟩ := ha
  right
  intro T ht
  obtain ⟨A,C,hA,hC,h₁,h₂,w,hw⟩ := pair h hr S T hs ht
  have hA' : A.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left (hs.card_pos.trans_le h₁))
  have hC' : C.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left (ht.card_pos.trans_le h₂))
  refine ⟨C,hC,hC',h₂,?_⟩
  have hl := hbad A hA hA' h₁
  have hm := bit_rank_drop (f := f) (Subtype.val : ↥A → X) (Subtype.val : ↥C → Y)
    (fun i j => hw _ i.property _ j.property)
  rw [matrix_eq] at hq hl
  have hs' := hm.resolve_left (fun hle => hl.not_ge (hle.trans hq))
  change (commMatrix (fun x (j : ↥C) => f x j)).transpose.rank ≤ q
  rw [Matrix.rank_transpose,matrix_eq]
  exact hs'.trans hq

theorem Narrow.left (h : Narrow f b q) (hr : (commMatrix f).rank ≤ r)
    (step : ∀ g : X → Y → Bool, (commMatrix g).rank ≤ q → Within g a c) :
    Within f (b+height r+a) c := by
  unfold Narrow at h
  obtain ⟨I,_,u,p,v,hi,hp,hv⟩ := Turns.blocks (X := X) (Y := Y) (f := f) (a := b)
    (P := fun A : Finset X => (commMatrix (fun (i : ↥A) y => f i y)).rank ≤ q) hr h
  refine choose_left hi p (fun i x y => f (v i x) y) ?_ (fun x y => congrFun (hv x) y)
  intro i
  exact step _ ((Matrix.rank_submatrix_le (commMatrix (fun (z : ↥(u i)) y => f z y))
    (v i) id).trans (hp i).2)

end LogRank.Asym
