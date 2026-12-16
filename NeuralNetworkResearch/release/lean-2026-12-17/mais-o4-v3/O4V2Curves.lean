import O4V2CapTails
/-! # Local two-slope estimates, with exact bias held fixed -/
open Set
namespace MAIS.O4.V2.Center
noncomputable section
open Slice

def S (a c : ℝ) := a^2+c^2
def R (a c : ℝ) := (a^3+c^3)/192+(a+c)*(a*c)/384
def QH (a c w : ℝ) := (w/48+3/256)*S a c + (w/128+1/384)*(a*c) - R a c
def QC (a c w : ℝ) := (7/1536-w/96)*S a c + (1/384-w/256)*(a*c) + R a c/2
def J (a c : ℝ) := 4*a^2 / (1/2+a) + 4*c^2 / (1/2+c)
def K (a c : ℝ) := (4*S a c + (4+8*(a+c))*(a*c)) / ((1/2+a)*(1/2+c))
def RemH (a c w : ℝ) :=
  QH a c w + ((3/64 - w/256)*w^3)*J a c + ((1/256-w/3840)*w^4)*K a c
def RemC (a c w : ℝ) :=
  QC a c w + (w^4/512)*J a c + (w^5/7680)*K a c

def Axis (a : ℝ) := -(1/160) ≤ a ∧ a ≤ 1/160
def Bias (w : ℝ) := 1/80 ≤ w ∧ w ≤ 1/40

variable {a c w : ℝ} (ha : Axis a) (hc : Axis c) (hw : Bias w)

theorem sn (a c : ℝ) : 0 ≤ S a c := by unfold S; positivity
theorem prod (a c : ℝ) : -(S a c/2) ≤ a*c ∧ a*c ≤ S a c/2 := by
  unfold S
  constructor <;> linarith only [sq_nonneg (a-c),sq_nonneg (a+c)]

include ha hc in
theorem cubic : -(S a c / 20000) ≤ R a c ∧ R a c ≤ S a c / 20000 := by
  have hL : -(1/80) ≤ a+c ∧ a+c ≤ 1/80 := by
    constructor <;> linarith only [ha.1,ha.2,hc.1,hc.2]
  have hP := prod a c
  have hb : |(a+c)*(a*c)| ≤ (1/80)*(S a c/2) := by
    rw [abs_mul]; exact mul_le_mul (abs_le.mpr hL) (abs_le.mpr hP)
      (abs_nonneg _) (by norm_num)
  have cube {x : ℝ} (h : Axis x) : |x^3| ≤ (1/160)*x^2 := by
    rw [pow_succ',abs_mul,abs_of_nonneg (sq_nonneg x)]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr h) (sq_nonneg x)
  have hh := abs_le.mp ((abs_add_le (a^3) (c^3)).trans (add_le_add (cube ha) (cube hc)))
  obtain ⟨r,s⟩ := abs_le.mp hb
  unfold R
  unfold S at *
  constructor <;> linarith only [hh.1,hh.2,r,s,sq_nonneg a,sq_nonneg c]

include ha hc hw in
theorem curves : S a c/100 ≤ QH a c w ∧ 0 ≤ QC a c w ∧ QC a c w ≤ 59/10000*S a c := by
  have hP := prod a c
  have hR := cubic ha hc
  have hu := mul_le_mul_of_nonneg_right hw.2 (sn a c)
  have hl := mul_le_mul_of_nonneg_right hw.1 (sn a c)
  have h1 := mul_le_mul_of_nonneg_left hP.1 (show 0 ≤ w by linarith only [hw.1])
  have h2 := mul_le_mul_of_nonneg_left hP.2 (show 0 ≤ w by linarith only [hw.1])
  unfold QH QC
  refine ⟨?_,?_,?_⟩ <;> linarith only [hP.1,hP.2,hR.1,hR.2,hu,hl,h1,h2,sn a c]

include ha hc in
theorem remainders : (0 ≤ J a c ∧ J a c ≤ 9*S a c) ∧ (0 ≤ K a c ∧ K a c ≤ 30*S a c) := by
  have inv {x : ℝ} (h : Axis x) : 0 ≤ 4*x^2/(1/2+x) ∧ 4*x^2/(1/2+x) ≤ 9*x^2 := by
    have hx : 0 < 1/2 + x := by linarith only [h.1]
    refine ⟨div_nonneg (by positivity) hx.le, (div_le_iff₀ hx).mpr ?_⟩
    linarith only [mul_le_mul_of_nonneg_right h.1 (sq_nonneg x),sq_nonneg x]
  have hp := prod a c
  have hu : |4+8*(a+c)| ≤ 5 := by
    rw [abs_le];constructor <;> linarith only [ha.1,ha.2,hc.1,hc.2]
  have he : |(4+8*(a+c))*(a*c)| ≤ 5*(S a c/2) := by
    rw [abs_mul]
    exact mul_le_mul hu (abs_le.mpr hp) (abs_nonneg _) (by norm_num)
  have h1 : 49/100 ≤ 1/2+a := by linarith only [ha.1]
  have h2 : 49/100 ≤ 1/2+c := by linarith only [hc.1]
  have hd := mul_le_mul h1 h2 (by norm_num) (by linarith only [h1])
  have hp' : 0 < (1/2+a)*(1/2+c) := by linarith only [hd]
  unfold J K
  refine ⟨⟨add_nonneg (inv ha).1 (inv hc).1,?_⟩,div_nonneg ?_ hp'.le,(div_le_iff₀ hp').mpr ?_⟩
  · unfold S; linarith only [(inv ha).2,(inv hc).2]
  · linarith only [(abs_le.mp he).1,sn a c]
  · linarith only [(abs_le.mp he).2,mul_le_mul_of_nonneg_left hd (sn a c),sn a c]

include ha hc hw in
theorem rem_bounds :
    S a c/100 ≤ RemH a c w ∧ 0 ≤ RemC a c w ∧ RemC a c w ≤ 3/500*S a c := by
  obtain ⟨hj,hk⟩ := remainders ha hc
  obtain ⟨hh,hl,hu⟩ := curves ha hc hw
  have hw0 : 0 ≤ w := by linarith only [hw.1]
  have h4 := pow_le_pow_left₀ hw0 hw.2 4
  have h5 := pow_le_pow_left₀ hw0 hw.2 5
  have hu4 := mul_le_mul h4 hj.2 hj.1 (by norm_num)
  have hu5 := mul_le_mul h5 hk.2 hk.1 (by norm_num)
  unfold RemH RemC
  refine ⟨?_,?_,?_⟩
  · exact (hh.trans (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg (by linarith only [hw.2]) (by positivity)) hj.1))).trans
      (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by linarith only [hw.2]) (by positivity)) hk.1))
  · exact add_nonneg (add_nonneg hl (mul_nonneg (by positivity) hj.1)) (mul_nonneg (by positivity) hk.1)
  · linarith only [hu,hu4,hu5,sn a c]

#print axioms rem_bounds
end
end MAIS.O4.V2.Center

