module

public import LogRank.PolarRepeat

/-! Ten further bits give both players at least fifteen sixteenths, with all intermediate fractions rounded down. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Polar

open Finset Matrix LogRankConjecture Relay
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {f : X → Y → Bool} {x y a b u v s t : ℝ}
  {R : Finset X} {C : Finset Y}

theorem Frequent.ab (h : Frequent f x y c) (hx : 0 ≤ x) (hy : y ≤ 1)
    (ha : a ≤ x*x) (hb : b ≤ 1-(1-y)*(1-y)) :
    Frequent f a b (c+1) := by
  have hg : Frequent f x (1-(1-y)) c := by rwa [sub_sub_cancel]
  exact (hg.square hx (sub_nonneg.mpr hy)).weaken ha hb le_rfl

theorem Frequent.ba (h : Frequent f x y c) (hx : x ≤ 1) (hy : 0 ≤ y)
    (ha : a ≤ 1-(1-x)*(1-x)) (hb : b ≤ y*y) :
    Frequent f a b (c+1) :=
  (h.transpose.ab hy hx hb ha).transpose

theorem balance (h : Frequent f (3/5) (3/5) c) :
    Frequent f (15/16) (15/16) (c+10) := by
  have h1 := h.ab (a := 360/1000) (b := 840/1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := h1.ba (a := 590/1000) (b := 705/1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := h2.ba (a := 831/1000) (b := 497/1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := h3.ab (a := 690/1000) (b := 746/1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := h4.ba (a := 903/1000) (b := 556/1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := h5.ab (a := 815/1000) (b := 802/1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 := h6.ab (a := 664/1000) (b := 960/1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 := h7.ba (a := 887/1000) (b := 921/1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := h8.ba (a := 987/1000) (b := 848/1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact h9.ab (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end LogRank.Polar
