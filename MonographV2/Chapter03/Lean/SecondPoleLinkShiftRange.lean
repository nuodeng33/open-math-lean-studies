import SecondPoleLinkLowProjection
import SecondPoleLinkRows

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB MultiplicationBudget.StagesB
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 14000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

/-- Comparing with s² eliminates a competing constant displacement. -/
theorem shift_c_strict (t c s f O L E W : K) (A : Γ)
    (hA : A<1) (hs : 1<v s) (ht : v t<v s) (h2 : v 2=1)
    (hf : v f≤A) (ho : v O≤A) (hl : v L≤A) (he : v E≤1) (hw : v W≤A)
    (h : 2*c*s-t^2*f+O+t*L-s*E-s^2*W=0) :
    v c<v s := by
  have hp := zero_lt_one.trans hs
  have hh : v s<v s^2 := by rw [pow_two];exact lt_mul_of_one_lt_left hp hs
  have hm := hs.trans hh
  have htf : v (t^2*f)<v s^2 := by
    rw [map_mul,map_pow]
    exact (mul_le_of_le_one_right zero_le (hf.trans hA.le)).trans_lt
      (pow_lt_pow_left₀ ht zero_le (by decide))
  have hL : v (t*L)<v s^2 := by
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le (hl.trans hA.le)).trans_lt (ht.trans hh)
  have hE : v (s*E)<v s^2 := by
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le he).trans_lt hh
  have hW : v (s^2*W)<v s^2 := by
    rw [map_mul,map_pow]
    exact mul_lt_of_lt_one_right (pow_pos hp _) (hw.trans_lt hA)
  have h' : v (2*c*s)<v s^2 := by
    rw [show 2*c*s=t^2*f-O-t*L+s*E+s^2*W by linear_combination h]
    exact v.map_add_lt (v.map_add_lt (v.map_sub_lt
      (v.map_sub_lt htf (ho.trans_lt (hA.trans hm))) hL) hE) hW
  rw [map_mul,map_mul,h2,one_mul,pow_two] at h'
  exact (mul_lt_mul_iff_left₀ hp).mp h'

theorem shift_r_bound (t c s r H L e J : K) (A B : Γ)
    (hs : 1<v s) (ht : v t<v s) (hc : v c<v s) (h2 : v 2=1)
    (hh : v H≤A*B) (hl : v L≤A*B) (he : v e≤A*B) (hj : v J≤A*B)
    (h : 0=H-t*J+s*L-c*e+2*s*r) : v r≤A*B := by
  have h' : v (2*s*r)≤v s*(A*B) := by
    rw [show 2*s*r=c*e-(H-t*J+s*L) by linear_combination -h]
    apply v.map_sub_le
    · rw [map_mul];exact mul_le_mul hc.le he zero_le zero_le
    apply v.map_add_le
    · apply v.map_sub_le
      · exact hh.trans (le_mul_of_one_le_left zero_le hs.le)
      rw [map_mul];exact mul_le_mul ht.le hj zero_le zero_le
    rw [map_mul];exact mul_le_mul_of_nonneg_left hl zero_le
  rw [map_mul,map_mul,h2,one_mul] at h'
  exact (mul_le_mul_iff_right₀ (zero_lt_one.trans hs)).mp h'

theorem shift_b_weight (t c s r g O L D W P S H : K) (B : Γ)
    (hs : 1<v s) (ht : v t<v s) (hc : v c<v s) (h2 : v 2=1) (hb : 0<B)
    (hg : v g≤B) (ho : v O≤B) (hl : v L≤B) (hd : v D≤B) (hw : v H≤B)
    (hr : v r≤B) (hp : v P≤1) (hv : v S≤1)
    (h : 2*c*r-t^2*g=c*H-O-t*L+s*D+s^2*W+r*(P-2*S*s)) : v W<B := by
  have hsp := zero_lt_one.trans hs
  have hh : v s<v s^2 := by rw [pow_two];exact lt_mul_of_one_lt_left hsp hs
  have small (a b : K) (ha : v a<v s^2) (hb' : v b≤B) : v (a*b)<v s^2*B := by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_left hb' zero_le).trans_lt (mul_lt_mul_of_pos_right ha hb)
  have ht' : v (t^2)<v s^2 := by
    rw [map_pow];exact pow_lt_pow_left₀ ht zero_le (by decide)
  have hR : v (P-2*S*s)<v s^2 := by
    apply v.map_sub_lt (hp.trans_lt (hs.trans hh))
    rw [map_mul,map_mul,h2,one_mul]
    exact (mul_le_of_le_one_left zero_le hv).trans_lt hh
  have h' : v (s^2*W)<v s^2*B := by
    rw [show s^2*W=2*c*r-t^2*g-c*H+O+t*L-s*D-(P-2*S*s)*r by linear_combination -h]
    have hO : v O<v s^2*B := ho.trans_lt (lt_mul_of_one_lt_left hb (hs.trans hh))
    have hC : v (2*c)<v s^2 := by rw [map_mul,h2,one_mul];exact hc.trans hh
    exact v.map_sub_lt (v.map_sub_lt (v.map_add_lt (v.map_add_lt
      (v.map_sub_lt (v.map_sub_lt (small _ _ hC hr) (small _ _ ht' hg))
        (small _ _ (hc.trans hh) hw)) hO) (small _ _ (ht.trans hh) hl))
      (small _ _ hh hd)) (small _ _ hR hr)
  rw [map_mul,map_pow] at h'
  exact (mul_lt_mul_iff_right₀ (pow_pos hsp 2)).mp h'

#print axioms shift_c_strict
#print axioms shift_r_bound
#print axioms shift_b_weight
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
