module

public import LogRank.ColumnCostBudget

/-! A single real subtable works in both orientations for every parameter choice below the given depth. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ColumnCost

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BinaryGrowth StatePick
variable {ε : ℝ} [Fintype X] [Fintype Y] [Fintype Z]

variable {f : X → Y → Bool} {a p j u : ℕ}

open Abundant

def Small (f : X → Y → Bool) (p a : ℕ) : Prop :=
  ∃ q k d n, 0 < k ∧ q+3 ≤ n ∧ a ≤ 2^n ∧ spend q k d n ≤ p ∧ Portfolio f q k d

theorem obstruction_both (hr : (commMatrix f).rank ≤ r) (ha : 0 < a)
    (he : r ≤ a*4^j+1) (hn : Cascade.price r (8*p+3) j < detCommComplexity f) :
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (_ : Nonempty I) (_ : Nonempty J)
      (l : I ↪ X) (e : J ↪ Y), let g := fun i j => f (l i) (e j)
      ¬ Small g (8*p) (2*a) ∧ ¬ Small (Function.swap g) (8*p) (2*a) := by
  obtain ⟨I,J,_,_,l,e,s,m,S,T,_,hm,hc⟩ := Cascade.witness hr he hn
  let _ := hc.left.nonempty.to_subtype
  let _ := hc.right.nonempty.to_subtype
  have hx := Cascade.uniform hc ha hm
  have hy := Cascade.uniform hc.swap ha hm
  let u : ↥S ↪ X := (Function.Embedding.subtype (fun i => i ∈ S)).trans l
  let v : ↥T ↪ Y := (Function.Embedding.subtype (fun i => i ∈ T)).trans e
  rw [← Nat.zero_add (8*p+3)] at hx hy
  refine ⟨↥S,↥T,inferInstance,inferInstance,inferInstance,inferInstance,u,v,?_,?_⟩
  · rintro ⟨q,k,d,n,hk,hq,hb,hs,hw⟩
    exact excludes (f := fun i j => f (u i) (v j)) (hy.balance (U := T) (V := S)
      (q := 0) (l := p) Subset.rfl Subset.rfl (by simp) (by simp)) hk hq hb hs hw
  rintro ⟨q,k,d,n,hk,hq,hb,hs,hw⟩
  exact excludes (f := fun i j => f (u j) (v i)) (hx.balance (U := S) (V := T)
    (q := 0) (l := p) Subset.rfl Subset.rfl (by simp) (by simp)) hk hq hb hs hw

theorem protocol (hr : (commMatrix f).rank ≤ r) (ha : 0 < a)
    (he : r ≤ a*4^j+1)
    (hh : ∀ {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
      (l : I ↪ X) (e : J ↪ Y), let g := fun i j => f (l i) (e j)
      Small g (8*p) (2*a) ∨ Small (Function.swap g) (8*p) (2*a)) :
    detCommComplexity f ≤ Cascade.price r (8*p+3) j := by
  by_contra! hn
  obtain ⟨I,J,_,_,_,_,l,e,h₀,h₁⟩ := obstruction_both hr ha he hn
  exact (hh l e).elim h₀ h₁

end LogRank.ColumnCost
