module

public import LogRank.PolarRatio

/-! One of the first three partial products always meets the same quantitative criterion. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Polar

open Finset Matrix LogRankConjecture Relay
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {f : X → Y → Bool} {x y a b u v s t : ℝ}
  {R : Finset X} {C : Finset Y}

theorem third (hu : 0 < u) (hw : u ≤ 1) (hx : x ≤ 1) (hx' : 1/3 ≤ x)
    (hb : 0 ≤ b) (hb' : 3/4 ≤ b) (ha : a ≤ 1)
    (hg : u ≤ x-y) (hh : u ≤ a-b) (ht : 0 ≤ t) (hs : u ≤ s-t) :
    Ready u (x*a*s) (y*b*t) := by
  have hx₀ : 0 ≤ x := by linarith
  have hk : 2*x*b+0 ≤ x+b := by
    linarith only [mul_le_mul_of_nonneg_left (show b ≤ 1 by linarith) hx₀,
      mul_le_mul_of_nonneg_right hx hb]
  have hz := product hu hw hx hx' hb hg hh 0 hk
  have hp : 1/4 ≤ x*a := by
    linarith only [mul_le_mul_of_nonneg_right hx' (show 0 ≤ a by linarith),
      show 3/4 ≤ a by linarith]
  have hn := sub_nonneg.mpr hw
  unfold Ready
  linarith only [mul_le_mul_of_nonneg_right hz ht,
    mul_le_mul_of_nonneg_left hs (mul_nonneg hn (show 0 ≤ x*a by linarith)),
    mul_le_mul_of_nonneg_left hp (mul_nonneg hn hu.le)]

theorem Portion.weaken (hp : Portion f R C x y c) (hd : c ≤ d) :
    Portion f R C x y d := by
  obtain ⟨A,B,ha,hb,h₁,h₂,P,hp,he⟩ := hp
  exact ⟨A,B,ha,hb,h₁,h₂,P,hp.trans hd,he⟩

theorem chain (h : Adaptive f u c) (hu : 0 < u) (hw : u ≤ 1) (R : Finset X) (C : Finset Y) :
    ∃ x y : ℝ, x ≤ 1 ∧ 0 ≤ y ∧ y ≤ x ∧ Ready u x y ∧ Portion f R C x y (c+2) := by
  obtain ⟨x,y,hx,hy,hg,H⟩ := h R C
  by_cases hi : x ≤ 1/3
  · exact ⟨x,y,hx,hy,by linarith,first hu hw hi hg,H.weaken (by omega)⟩
  have hj : 1/3 ≤ x := le_of_not_ge hi
  obtain ⟨a,b,ha,hb,hh,G⟩ := branch H h hu
  have ha' : 0 ≤ a := by linarith
  have hxy : x*a ≤ 1 := (mul_le_of_le_one_left ha' hx).trans ha
  have hq := mul_nonneg hy hb
  have hd := mul_le_mul (show y ≤ x by linarith) (show b ≤ a by linarith)
    hb (show 0 ≤ x by linarith)
  by_cases hi : b ≤ 3/4
  · exact ⟨x*a,y*b,hxy,hq,hd,second hu hw hx hj hb hi hg hh,G.weaken (by omega)⟩
  obtain ⟨s,t,hz,ht,hs,K⟩ := branch G h hu
  exact ⟨x*a*s,y*b*t,(mul_le_of_le_one_left (by linarith) hxy).trans hz,mul_nonneg hq ht,
    mul_le_mul hd (by linarith) ht (hq.trans hd),third hu hw hx hj hb
    (le_of_not_ge hi) ha hg hh ht hs,K.weaken (by omega)⟩

end LogRank.Polar
