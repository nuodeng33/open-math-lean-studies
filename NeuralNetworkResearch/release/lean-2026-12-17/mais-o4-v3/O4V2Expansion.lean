import O4V2Curves
/-! # Exact clipped chamber with both signed slopes negative -/
open Set
namespace MAIS.O4.V2.Center
noncomputable section
open Slice

variable {a c w : ℝ} (ha : Axis a) (hc : Axis c) (hw : Bias w)

include ha hc hw in
private theorem low (n : ℕ) (hn : 0 < n) :
    vertex n (-(1/2+a)) (-(1/2+c)) w =
      9/16*w^n + 3/16*(w^(n+1)/(((n:ℝ)+1)*(1/2+a))+
                         w^(n+1)/(((n:ℝ)+1)*(1/2+c))) +
        1/16*w^(n+2)/(((n:ℝ)+1)*((n:ℝ)+2)*(1/2+a)*(1/2+c)) := by
  have hw' : 0 ≤ w := by linarith only [hw.1]
  have h1 : w + -(1/2+a) ≤ 0 := by linarith only [hw.2,ha.1]
  have h2 : w + -(1/2+c) ≤ 0 := by linarith only [hw.2,hc.1]
  have h3 : w + -(1/2+a) + -(1/2+c) ≤ 0 := by linarith only [hw.2,ha.1,hc.1]
  simp only [vertex,relu,max_eq_right hw',max_eq_left h1,max_eq_left h2,max_eq_left h3,
    zero_pow (Nat.ne_of_gt (Nat.succ_pos _)),zero_sub,sub_zero,neg_zero,zero_add]
  simp only [mul_neg,neg_mul,neg_neg,neg_div_neg_eq]

include ha hc hw in
private theorem high (n : ℕ) :
    vertex n (-(1/2+a)) (-(1/2+c)) (1+w) =
      9/16*(1+w)^n + 3/16*(((1+w+ -(1/2+a))^(n+1)-(1+w)^(n+1))/(((n:ℝ)+1)* -(1/2+a))+
          ((1+w+ -(1/2+c))^(n+1)-(1+w)^(n+1))/(((n:ℝ)+1)* -(1/2+c))) +
       1/16*((1+w+ -(1/2+a)+ -(1/2+c))^(n+2)-(1+w+ -(1/2+a))^(n+2)-
        (1+w+ -(1/2+c))^(n+2)+(1+w)^(n+2))/
          (((n:ℝ)+1)*((n:ℝ)+2)* -(1/2+a)* -(1/2+c)) := by
  have h0 : 0 ≤ 1+w := by linarith only [hw.1]
  have h1 : 0 ≤ 1+w + -(1/2+a) := by linarith only [hw.1,ha.2]
  have h2 : 0 ≤ 1+w + -(1/2+c) := by linarith only [hw.1,hc.2]
  have h3 : 0 ≤ 1+w + -(1/2+a) + -(1/2+c) := by linarith only [hw.1,ha.2,hc.2]
  simp only [vertex,relu,max_eq_right h0,max_eq_right h1,max_eq_right h2,max_eq_right h3]

include ha hc hw in
set_option maxHeartbeats 4400000 in
theorem expansionH : sqScore (-(1/2+a)) (-(1/2+c)) w =
    Pencil.H w + dH w * (a+c) + RemH a c w := by
  have ha0 : 0 < 1/2+a := by linarith only [ha.1]
  have hc0 : 0 < 1/2+c := by linarith only [hc.1]
  rw [sqScore,low ha hc hw 2 (by decide),high ha hc hw 3,low ha hc hw 3 (by decide)]
  unfold Pencil.H dH RemH J K QH S R
  norm_num only [Nat.cast_ofNat]
  generalize hy : (1:ℝ)/2+a = y at *
  generalize hz : (1:ℝ)/2+c = z at *
  field_simp
  subst y z
  ring

include ha hc hw in
set_option maxHeartbeats 4400000 in
theorem expansionC : crossScore (-(1/2+a)) (-(1/2+c)) w =
    Pencil.C w + dC w * (a+c) + RemC a c w := by
  have ha0 : 0 < 1/2+a := by linarith only [ha.1]
  have hc0 : 0 < 1/2+c := by linarith only [hc.1]
  rw [crossScore,high ha hc hw 2,high ha hc hw 3,low ha hc hw 3 (by decide)]
  unfold Pencil.C dC RemC J K QC S R
  norm_num only [Nat.cast_ofNat]
  generalize hy : (1:ℝ)/2+a = y at *
  generalize hz : (1:ℝ)/2+c = z at *
  field_simp
  subst y z
  ring

include ha in
theorem pot_up : pot (-(1/2+a)) ≤ 2*a - 199/100*a^2 := by
  unfold pot
  rw [div_le_iff₀ (by positivity)]
  have h : a^2 ≤ (1/160)^2 := sq_le_sq.mpr (by
    rw [abs_of_pos (by norm_num : (0:ℝ) < 1/160)]
    exact abs_le.mpr ha)
  have aux : 0 ≤ 2 + 4*a - 796*a^2 := by linarith only [h,ha.1]
  linarith only [mul_nonneg aux (sq_nonneg a)]

#print axioms expansionH
#print axioms expansionC
#print axioms pot_up
end
end MAIS.O4.V2.Center

