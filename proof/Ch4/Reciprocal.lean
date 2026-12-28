module

public import Ch4.BFinite

@[expose] public section

/-! Chapter 4 §4.6. In the reciprocal chart the two possible dominant
columns give, respectively, a mixed scalar equation and a linear solve. -/
namespace MultiplicationBudget.BUniform
open Set Metric PairB PairBBound
noncomputable section

def baseX (z : Data) (t : ℝ) := z.1 2+t*z.2.1 0
def baseZ (z : Data) (t : ℝ) := z.1 3+t*z.2.1 1
def byRows (z : Data) (t : ℝ) := fixedRows z t (z.2.1 0)
def byInput (z : Data) (t : ℝ) := fixedInput z t (z.1 2)
def kBound (P : Mixed) (z : Data) (t : ℝ) := |P.k+2*P.w*baseZ z t|
def mBound (P : Mixed) (z : Data) (t : ℝ) := |P.m+2*P.w*baseX z t|

structure Bounds (z : Data) (t M : ℝ) : Prop where
  pos : 1 ≤ M
  big : ‖x z‖ ≤ M
  ht : |t| ≤ 1/8
  tail : (M+8)*|t| ≤ 1/8
  lower : 1/2 ≤ |weight z t|
  upper : |weight z t| ≤ 2
  rh : |(byRows z t).h| ≤ 1
  rj : |(byRows z t).j| ≤ 1
  il : |(byInput z t).l| ≤ 1/4
  small : |2*x z 0*(byRows z t).q| ≤ 1/2
  kr : kBound (byRows z t) z t ≤ M
  mr : mBound (byRows z t) z t ≤ M
  ki : kBound (byInput z t) z t ≤ M
  mi : mBound (byInput z t) z t ≤ M

variable {z : Data} {t M δ a : ℝ}

theorem rows_column (h : cond z 1 t) :
    hom z 1 t = (byRows z t).column (baseX z t) (baseZ z t) (x z 2) := by
  conv_lhs => arg 1; rw [cond_make h]
  exact fixedRows_eq ..

theorem input_column (h : cond z 1 t) :
    hom z 1 t = (byInput z t).column (baseX z t) (baseZ z t) (x z 2) := by
  conv_lhs => arg 1; rw [cond_make h]
  exact fixedInput_eq ..

theorem small_column (h : cond z 1 t) (hb : Bounds z t M)
    (hd : 0 < δ) (hs : δ ≤ 1) (hr : δ ≤ ‖x z‖)
    (hw : ∀ j, ‖x z‖ * |hom z 1 t j-a*x z j| ≤ δ^2) :
    Repair z δ (Mixed.bound M) := by
  let P := byRows z t
  have hj (i : Fin 3) :
      ‖x z‖ * |P.column (baseX z t) (baseZ z t) (x z 2) i-a*x z i| ≤ δ^2 := by
    have hi := hw i
    rw [rows_column h] at hi
    exact hi
  obtain ⟨U,V,r,b,h₁,h₂,h₃,hU,hV,hR⟩ :=
    P.close_zero (X:=baseX z t) (Z:=baseZ z t) (x:=x z 0) (y:=x z 1)
      (z:=x z 2) (ℓ:=a) hd hs hr hb.lower hb.upper hb.rh hb.rj
      (hj 0) (hj 1) (hj 2) hb.kr hb.mr (coord_norm _ 0) (coord_norm _ 1) hb.big hb.small
  let w := make z t (U-t*z.2.1 0) (V-t*z.2.1 1) (z.2.1 0) (z.2.1 1) r
  have he : hom w 1 t = b • x w := by
    unfold w
    rw [fixedRows_eq,sub_add_cancel,sub_add_cancel,make_x]
    funext i
    fin_cases i
    · exact h₁
    · exact h₂
    · exact h₃
  refine ⟨w,pass_reciprocal (make_cond ..) ?_,?_⟩
  · rw [he]
    exact parallel.scale (x w) b 
  have hm : 0 ≤ Mixed.bound M*δ := (abs_nonneg _).trans hU
  conv_lhs => arg 2; rw [cond_make h]
  apply make_close z (hb.ht.trans (by norm_num))
  · rwa [sub_sub,add_comm (t*z.2.1 0)]
  · rwa [sub_sub,add_comm (t*z.2.1 1)]
  · simpa using hm
  · simpa using hm
  exact hR

theorem large_column (h : cond z 1 t) (hb : Bounds z t M) (hs : δ ≤ 1)
    (ha : |a| ≤ 1) (hw : ∀ j, |x z j-a*hom z 1 t j| ≤ δ) :
    Repair z δ (12+16*M) := by
  let P := byInput z t
  have hj (i : Fin 3) :
      |x z i-a*P.column (baseX z t) (baseZ z t) (x z 2) i| ≤ δ := by
    have hi := hw i
    rw [input_column h] at hi
    exact hi
  obtain ⟨u,v,r,hu,hv,hr,h₁,h₂,h₃⟩ :=
    P.close_large (X:=baseX z t) (Z:=baseZ z t) (x:=x z 0) (y:=x z 1)
      (z:=x z 2) hb.upper hb.ht ha rfl hb.rj hb.il (hj 0) (hj 1) (hj 2) hs hb.ki hb.mi hb.tail
  let w := make z t (z.1 2) (z.1 3) (z.2.1 0 + u) (z.2.1 1 + v) (x z 2 + r)
  have he : x w = a • hom w 1 t := by
    unfold w
    rw [fixedInput_eq,make_x]
    rw [mul_add,mul_add,←add_assoc,←add_assoc (z.1 3)]
    funext i
    fin_cases i
    · change z.2.1 0 + u + z.1 5 = _
      rw [add_right_comm]
      exact h₁
    · change z.2.1 1 + v + z.1 6 = _
      rw [add_right_comm]
      exact h₂
    · exact h₃
  refine ⟨w,pass_reciprocal (make_cond ..) ?_,?_⟩
  · rw [he]
    exact (parallel.scale (hom w 1 t) a).swap
  have hm := hb.pos
  have hd : 0 ≤ δ := (abs_nonneg _).trans (hw 0)
  have hr' := (abs_nonneg _).trans hr
  conv_lhs => arg 2; rw [cond_make h]
  apply make_close z (hb.ht.trans (by norm_num))
  · simpa using hr'
  · simpa using hr'
  · rw [add_sub_cancel_left]
    exact hu.trans (mul_le_mul_of_nonneg_right (by linarith) hd)
  · rw [add_sub_cancel_left]
    exact hv.trans (mul_le_mul_of_nonneg_right (by linarith) hd)
  rw [add_sub_cancel_left]
  exact hr

theorem reciprocal_projection (h : cond z 1 t) (hb : Bounds z t M)
    (hd : 0 < δ) (hs : δ ≤ 1) (hw : rankError z 1 t ≤ δ^2) :
    Repair z δ (max 1 (max (Mixed.bound M) (12+16*M))) := by
  by_cases hv : ‖x z‖ ≤ δ
  · obtain ⟨w,hw',hh⟩ := zero_column h (hb.ht.trans (by norm_num))
    exact ⟨w,hw',(hh.trans hv).trans (le_mul_of_one_le_left hd.le (le_max_left ..))⟩
  have hr : δ ≤ ‖x z‖ := le_of_not_ge hv
  have hpos : 0 < max ‖x z‖ ‖hom z 1 t‖ := hd.trans_le (hr.trans (le_max_left ..))
  rcases dichotomy hpos with ⟨a,_,_,ha⟩ | ⟨a,ha,hxy,he⟩
  · exact (small_column h hb hd hs hr (a:=a) (fun j => (ha j).trans hw)).mono hd.le
      ((le_max_left ..).trans (le_max_right ..))
  have hj (j : Fin 3) : |x z j-a*hom z 1 t j| ≤ δ := by
    apply le_of_mul_le_mul_left _ (hd.trans_le (hr.trans hxy))
    refine ((he j).trans hw).trans ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hr.trans hxy) hd.le
  exact (large_column h hb hs ha hj).mono hd.le ((le_max_right ..).trans (le_max_right ..))

#print axioms baseX
#print axioms baseZ
#print axioms byRows
#print axioms byInput
#print axioms kBound
#print axioms mBound
#print axioms Bounds
#print axioms rows_column
#print axioms input_column
#print axioms small_column
#print axioms large_column
#print axioms reciprocal_projection
end
end MultiplicationBudget.BUniform
