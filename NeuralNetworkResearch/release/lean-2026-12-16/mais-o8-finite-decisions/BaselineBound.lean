import AngleCert

/-! Arithmetic endpoint of the supplemental L=4, m=2 certificate.
These are the exact formulas and **not** an axiom about any event. The real
geometric identification and the certified extra-mass inequality must
still be supplied to use the transfer result for a physical event. -/
open Real
noncomputable section
namespace MAIS.CoinLine.AngleCert

def d : ℝ := 1/2 - (arctan √(32/4) + arctan √(68/400) + arctan √(51/625) +
    arctan √(153/289) + arctan √(9/25)) / (4*π)
def e : ℝ := 2*(arctan √(31/32) - √(31/32)/(63/32)) / π
def gridFloor : ℝ := 15238980008969 / (2:ℝ)^48

theorem d_lower : (25571989:ℝ)/100000000 ≤ d := by
  unfold d
  rw [le_sub_comm,div_le_iff₀ (by positivity)]
  linarith only [angle0,angle1,angle2,angle3,angle4,Real.pi_gt_d20]

theorem d_upper : d ≤ 1 := by
  have ha (x : ℝ) : 0 ≤ arctan √x := Real.arctan_nonneg.mpr (Real.sqrt_nonneg _)
  have h : 0 ≤ (arctan √(32/4) + arctan √(68/400) + arctan √(51/625) +
      arctan √(153/289) + arctan √(9/25)) / (4*π) :=
    div_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (ha _) (ha _)) (ha _))
      (ha _)) (ha _)) (by positivity)
  unfold d
  linarith only [h]

theorem e_lower : (17667745:ℝ)/100000000 ≤ e := by
  have hs : √((31:ℝ)/32) ≤ 98425098425148/100000000000000 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have hi : √((32:ℝ)/31) = (√((31:ℝ)/32))⁻¹ := by
    rw [← Real.sqrt_inv, inv_div]
  have ht := angle5
  rw [hi, Real.arctan_inv_of_pos (by positivity)] at ht
  unfold e
  rw [le_div_iff₀ Real.pi_pos]
  linarith only [Real.pi_gt_d20,hs,ht]

theorem baseline_lower : (38721739:ℝ)/100000000 ≤ d+(1-d)*e := by
  have h := mul_le_mul_of_nonneg_left e_lower (sub_nonneg.mpr d_upper)
  linarith only [h,d_lower]

theorem claimed_square : (194796:ℝ)/1000000 ≤ (d+(1-d)*e+gridFloor)^2 := by
  have h := add_le_add_left baseline_lower gridFloor
  rw [add_comm gridFloor,add_comm gridFloor] at h
  exact le_trans (b := (38721739/100000000+gridFloor)^2)
    (by norm_num [gridFloor])
    (pow_le_pow_left₀ (by unfold gridFloor; positivity) h 2)

theorem width_two_transfer {D E X : ℝ}
    (hd : d ≤ D) (hd' : D ≤ 1) (he : e ≤ E) (hx : gridFloor ≤ X) :
    (194796:ℝ)/1000000 ≤ (D+(1-D)*E+X)^2 := by
  have h := mul_le_mul_of_nonneg_left (e_lower.trans he) (sub_nonneg.mpr hd')
  have hl : 38721739/100000000+gridFloor ≤ D+(1-D)*E+X := by
    linarith only [h,d_lower.trans hd,hx]
  exact le_trans (b := (38721739/100000000+gridFloor)^2)
    (by norm_num [gridFloor])
    (pow_le_pow_left₀ (by unfold gridFloor; positivity) hl 2)

#print axioms claimed_square
#print axioms width_two_transfer
end MAIS.CoinLine.AngleCert
