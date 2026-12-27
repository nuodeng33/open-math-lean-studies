import SecondPoleLinkShiftGrade

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB MultiplicationBudget.StagesB
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 14000
variable {R : Type} [CommRing R] [Nontrivial R]

omit [Nontrivial R] in
theorem shift_third_tail {W : R[X]} (hw : Centered W 4) (V P : R[X]) (t c s r : R) :
    (shiftTail V W P t c s r).coeff 3=0-4*t*s*r+s^2*P.coeff 11+c*t*P.coeff 11 := by
  have h3 : W.coeff 3=0 := hw.prev (by decide)
  unfold shiftTail
  simp only [coeff_sub,coeff_C_mul,coeff_zero,coeff_add,small,shiftOrigin]
  simp only [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [Finset.sum_range_succ,coeff_X_pow,coeff_C,coeff_X,h3]
  ring

theorem shift_cut_third {Y T : R[X]} (hy : Centered Y 32) (ht : Centered T 12)
    (hl : (lOf Y T).coeff 7=0) (h10 : (pOf Y T).coeff 10=0)
    (h9 : (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11)
    (t c s r : R) :
    let V := vOf Y T
    let W := wOf Y T
    let L := lOf Y T
    let P := pOf Y T
    let D := cut V (X^2*V) 3
    let E := cut V (X*V) 3
    cut V (Y%ₘdFactor T W t c s r) 3= cut V (Y%ₘT) 3+
      t*cut V (shiftFirst T V W P) 3+t^2*cut V (shiftNext V W P L) 3-
      t^3*(2*W.coeff 2*W.coeff 1-V.coeff 3)-c*cut V P 3-2*c*t*L.coeff 3+
      s*cut V (shiftColumn T P 1) 3+r*cut V (shiftColumn T P 0) 3+
      s*t*cut V (shiftCross V W P L 1) 3+r*t*cut V (shiftCross V W P L 0) 3-
      3*t^2*(W.coeff 1*s+W.coeff 2*r)+
      (2*c*s-W.coeff 2*s^2)*D+(2*c*r-W.coeff 1*s^2)*E-
      s^2*L.coeff 3+2*s*r*cut V (X^3*V) 3+r^2*D+
      (0-4*t*s*r+s^2*P.coeff 11+c*t*P.coeff 11) := by
  let V := vOf Y T
  let W := wOf Y T
  let L := lOf Y T
  let U := shiftPair s r
  have hw : Centered W 4 := w_top hy ht
  have hv : Centered V 8 := v_top hy ht
  have hu : U.natDegree≤2 := shiftPair_bound _ _
  have hwu : (W*U).natDegree≤6 := natDegree_mul_le.trans (by rw [hw.degree];omega)
  have hh : cut V V 3=0 := by rw [cut,hv.top,one_mul,sub_self]
  have hL : cut V L 3=L.coeff 3 := by
    have h8 : L.coeff 8=0 := coeff_eq_zero_of_natDegree_lt (l_bound hy ht)
    rw [cut,h8,zero_mul,sub_zero]
  have hWU : cut V (W*U) 3=W.coeff 1*s+W.coeff 2*r := by
    rw [cut,coeff_eq_zero_above hwu (by decide : 6<8),zero_mul,sub_zero,coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ,U,shiftPair,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X]
  have hWW : cut V (W*W) 3=2*W.coeff 2*W.coeff 1-V.coeff 3 := by
    have h3 : W.coeff 3=0 := hw.prev (by decide)
    rw [cut,(hw.mul hw).top,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ,h3]
    ring
  have hU : U*V=C s*(X^2*V)+C r*(X*V) := by unfold U shiftPair;ring
  let J := shiftTail V W (pOf Y T) t c s r
  obtain ⟨hJ,h⟩ := shift_full_remainder hy ht hl h10 h9 t c s r
  change J.natDegree≤4 at hJ
  have hj' : cut V J 3=0-4*t*s*r+s^2*(pOf Y T).coeff 11+c*t*(pOf Y T).coeff 11 := by
    rw [cut,coeff_eq_zero_above hJ (by decide : 4<8),zero_mul,sub_zero]
    exact shift_third_tail hw V (pOf Y T) t c s r
  have hc := shift_cut_identity hy ht 3
  dsimp only at hc ⊢
  rw [h]
  unfold U V at hU
  unfold V W at hWW
  unfold V W U at hWU
  unfold V L at hL
  unfold J at hj'
  unfold W at hj'
  unfold V at hh hj'
  simp only [cut_add,cut_sub,cut_mul,hU,hWW,hWU,hL,hh,hj',hc]
  ring

theorem shift_third_identity {Y T : R[X]} (hy : Centered Y 32) (ht : Centered T 12)
    (hl : (lOf Y T).coeff 7=0) (h10 : (pOf Y T).coeff 10=0)
    (h9 : (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11)
    (t c s r : R) (hr : r^2=0) :
    let V := vOf Y T
    let W := wOf Y T
    let L := lOf Y T
    let P := pOf Y T
    let Z := Y%ₘdFactor T W t c s r
    (shiftForm T V W P L (Y%ₘT) 3).row t c s r (L.coeff 3-P.coeff 11)
      (W.coeff 1*s+W.coeff 2*r)-(4*t*s*r+c*t*P.coeff 11)=
      cut V Z 3-cut V (X^2*V) 3*Z.coeff 10-cut V (X*V) 3*Z.coeff 9 := by
  obtain ⟨_,h6,h5,_⟩ := three_low_slots hy ht hl h10 h9 t c s r
  have h := shift_cut_third hy ht hl h10 h9 t c s r
  dsimp only at h ⊢
  rw [h,h6,h5,hr]
  unfold ShiftForm.row shiftForm sevenA sevenB
  norm_num
  ring

#print axioms shift_third_tail
#print axioms shift_cut_third
#print axioms shift_third_identity
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
