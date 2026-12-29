module

public import LogRank.PolarChain

/-! Glue a leading patch to a short chain on its missed rows and retained columns. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Polar

open Finset Matrix LogRankConjecture Relay
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {f : X → Y → Bool} {x y a b u v s t : ℝ}
  {R : Finset X} {C : Finset Y}

def next (u : ℝ) := u+u*(1-u)/8

theorem extra (h : u ≤ x-y) (h₁ : x+y ≤ 1) (ha : a ≤ 1)
    (hb : b ≤ a) (he : Ready u a b) :
    next u ≤ (1-(1-x)*(1-a)) - (1-(1-y)*(1-b)) := by
  unfold Ready at he
  unfold next
  have hp : 0 ≤ 2-a-b := by linarith
  linarith only [he,mul_nonneg (sub_nonneg.mpr h) hp,
    mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr hb)]

theorem lead (hp : Portion f R C x y c) (hf : Adaptive f u c) (hu : 0 < u)
    (hw : u ≤ 1) (hx : x ≤ 1) (hy : 0 ≤ y) (h : u ≤ x-y) (h₁ : x+y ≤ 1) :
    Advantage f R C (next u) (c+3) := by
  obtain ⟨A,B,hA,hB,hx',hb,H⟩ := hp
  obtain ⟨a,b,ha,hb',hab,he,S,T,hS,hT,h₃,h₄,G⟩ := chain hf hu hw (R \ A) B
  have h₂ : 0 ≤ 1-y := by linarith
  have h₅ : 0 ≤ 1-b := by linarith
  have hb₁ : (1-(1-a))*((R \ A).card:ℝ) ≤ S.card := by rwa [sub_sub_cancel]
  have hx₁ : (1-(1-x))*(R.card:ℝ) ≤ A.card := by rwa [sub_sub_cancel]
  refine ⟨_,_,sub_le_self _ (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr ha)),?_,
    extra h h₁ ha hab he,
    A ∪ S,T,union_subset hA (hS.trans sdiff_subset),hT.trans hB,
    retained hA hx₁ hS hb₁ (sub_nonneg.mpr ha),?_,?_⟩
  · nlinarith [mul_nonneg hy h₅]
  · rw [sub_sub_cancel,mul_comm (1-y),mul_assoc]
    exact (mul_le_mul_of_nonneg_left hb h₅).trans h₄
  obtain ⟨P,hP,hP'⟩ := H
  obtain ⟨Q,hQ,hQ'⟩ := G
  have g := transpose (glue (f := Function.swap f) (R := B) (C := A) (S := T) (T := S)
    (c := c+2) (transpose (f := f) ⟨P,hP.trans (by omega),hP'⟩)
    (transpose (f := f) ⟨Q,hQ,hQ'⟩))
  rw [inter_eq_right.mpr hT] at g
  exact g

end LogRank.Polar
