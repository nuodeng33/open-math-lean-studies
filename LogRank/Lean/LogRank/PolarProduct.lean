module

public import LogRank.PolarPortion

/-! Select another patch inside the retained rows and missed columns. The two guaranteed ratios multiply. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Polar

open Finset Matrix LogRankConjecture Relay
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {f : X → Y → Bool} {x y a b u v s t : ℝ}
  {R : Finset X} {C : Finset Y}

theorem retained {A : Finset Y} (ha : A ⊆ C) (hy : (1-y)*C.card ≤ A.card)
    {B : Finset Y} (hb : B ⊆ C \ A) (ht : (1-t)*(C \ A).card ≤ B.card) (hp : 0 ≤ t) :
    (1-y*t)*C.card ≤ (A ∪ B).card := by
  have hd : Disjoint A B := disjoint_left.mpr (fun _ h₁ h₂ => (mem_sdiff.mp (hb h₂)).2 h₁)
  have hh : ((C \ A).card : ℝ) = C.card - (A.card : ℝ) := by
    rw [card_sdiff_of_subset ha, Nat.cast_sub (card_le_card ha)]
  rw [card_union_of_disjoint hd,Nat.cast_add]
  rw [hh] at ht
  linarith only [ht,mul_le_mul_of_nonneg_left hy hp]

theorem branch (hp : Portion f R C x y c)
    (hh : Adaptive f u d) (hu : 0 < u) :
    ∃ a b : ℝ, a ≤ 1 ∧ 0 ≤ b ∧ u ≤ a-b ∧
      Portion f R C (x*a) (y*b) (max c d+1) := by
  obtain ⟨A,B,hA,hB,h₁,h₂,hp⟩ := hp
  obtain ⟨a,b,ha,hb,h,S,T,hS,hT,h₃,h₄,hq⟩ := hh A (C \ B)
  have hx : 0 ≤ a := by linarith
  refine ⟨a,b,ha,hb,h,S,B ∪ T,hS.trans hA,union_subset hB (hT.trans sdiff_subset),?_,
    retained hB h₂ hT h₄ hb,?_⟩
  · rw [mul_comm x,mul_assoc]
    exact (mul_le_mul_of_nonneg_left h₁ hx).trans h₃
  obtain ⟨P,hP,he⟩ := hp
  obtain ⟨Q,hQ,hf⟩ := hq
  have hg := glue (f := f) (R := A) (C := B) (S := S) (T := T) (c := max c d)
    ⟨P,hP.trans (le_max_left _ _),he⟩ ⟨Q,hQ.trans (le_max_right _ _),hf⟩
  rwa [inter_eq_right.mpr hS] at hg

end LogRank.Polar
