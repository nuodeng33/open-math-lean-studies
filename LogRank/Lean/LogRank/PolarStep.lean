module

public import LogRank.PolarCore

/-! Reusing the successful rows against the missed columns squares one retained fraction and the other missed fraction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Polar

open Finset Matrix LogRankConjecture Relay
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {f : X → Y → Bool} {x y a b u v : ℝ}

theorem Frequent.transpose (hp : Frequent f x y c) : Frequent (Function.swap f) y x c := by
  intro U V
  obtain ⟨R,C,hR,hC,hr,hc,h⟩ := hp V U
  exact ⟨C,R,hC,hR,hc,hr,Polar.transpose h⟩

theorem Frequent.weaken (hp : Frequent f x y c) (hu : u ≤ x) (hv : v ≤ y)
    (hd : c ≤ d) : Frequent f u v d := by
  intro U V
  obtain ⟨R,C,hR,hC,hr,hc,P,hp,he⟩ := hp U V
  exact ⟨R,C,hR,hC,(mul_le_mul_of_nonneg_right hu (by positivity)).trans hr,
    (mul_le_mul_of_nonneg_right hv (by positivity)).trans hc,P,hp.trans hd,he⟩

theorem Frequent.square (hp : Frequent f x (1-y) c) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Frequent f (x*x) (1-y*y) (c+1) := by
  intro U V
  obtain ⟨R,C,hR,hC,hr,hc,h⟩ := hp U V
  obtain ⟨S,T,hS,hT,hs,ht,g⟩ := hp R (V \ C)
  have hVT : T ⊆ V := hT.trans sdiff_subset
  refine ⟨S,C ∪ T,hS.trans hR,union_subset hC hVT,?_,?_,?_⟩
  · rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hr hx).trans hs
  · have hz : Disjoint C T := disjoint_left.mpr (fun _ h₁ h₂ => (mem_sdiff.mp (hT h₂)).2 h₁)
    have hh : ((V \ C).card : ℝ) = V.card - (C.card : ℝ) := by
      rw [card_sdiff_of_subset hC, Nat.cast_sub (card_le_card hC)]
    rw [card_union_of_disjoint hz,Nat.cast_add]
    rw [hh] at ht
    linarith only [ht,mul_le_mul_of_nonneg_left hc hy]
  · rw [← inter_eq_right.mpr hS]
    exact glue h g

theorem Frequent.inflate (hp : Frequent f (1-x) y c) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Frequent f (1-x*x) (y*y) (c+1) :=
  (hp.transpose.square hy hx).transpose

end LogRank.Polar
