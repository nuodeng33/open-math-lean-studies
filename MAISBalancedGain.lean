module

public import MAISBalancedMoments

@[expose] public section

/-! Two direct comparisons against boundary gains rule out all offsets outside [0,1]. -/
open Set
namespace MAIS.AlignmentFrontier.Tied.Pair
noncomputable section
variable {s a b : ℝ}

theorem left_zero (s : ℝ) (hb : b ≤ -1) : HC s b = 0 ∧ HH s b = 0 := by
  rw [HC_eq,HH_eq]
  simp [relu,max_eq_left (show 1+b ≤ 0 by linarith),max_eq_left (show b ≤ 0 by linarith),
    max_eq_left (show b-1 ≤ 0 by linarith)]

theorem left_moments (s : ℝ) (hb : -1 < b) (hb' : b < 0) :
    HC s b = s*(1-s)*((1+b)^2/2-(1+b)^3/6) + (1-s)^2*((1+b)^3/6-(1+b)^4/24) ∧
    HH s b = s*(1-s)*(1+b)^3/3 + (1-s)^2*(1+b)^4/12 := by
  rw [HC_eq,HH_eq]
  simp only [relu,max_eq_right (show 0 ≤ 1+b by linarith),max_eq_left hb'.le,
    max_eq_left (show b-1 ≤ 0 by linarith)]
  constructor <;> ring

set_option maxHeartbeats 1400000 in
theorem left_gain (hs : 0 < s) (hs' : s < 1) (hb : -1 < b) (hb' : b < 0) :
    0 < HH s b ∧ HC s b ^ 2 / HH s b < gain s 0 := by
  have hq := sub_pos.mpr hs'
  have hr : 0 < 1+b := by linarith
  obtain ⟨hC,hH⟩ := left_moments s hb hb'
  have hHpos : 0 < HH s b := by rw [hH]; positivity
  refine ⟨hHpos,?_⟩
  unfold gain
  rw [div_lt_div_iff₀ hHpos (H_pos hs hs' (left_mem_Icc.mpr zero_le_one)), ← sub_pos]
  let z := -b
  let r := 1+b
  let q := 1-s
  have hz : 0 < z := neg_pos.mpr hb'
  have hr' : 0 < r := hr
  have hq' : 0 < q := hq
  have he : C s 0 ^ 2 * HH s b - HC s b ^ 2 * H s 0 =
      z*r^3*q^3/6912 *
       (q^3*(9*z^3*r + 36*z^2*r^2 + 38*z*r^3 + 12*r^4) +
        s*q^2*(36*z^4 + 228*z^3*r + 456*z^2*r^2 + 352*z*r^3 + 92*r^4) +
        s^2*q*(192*z^4 + 880*z^3*r + 1312*z^2*r^2 + 784*z*r^3 + 160*r^4) +
        s^3*(256*z^4 + 704*z^3*r + 640*z^2*r^2 + 192*z*r^3)) := by
    rw [hC,hH]
    unfold C H variance z r q
    ring
  rw [he]
  positivity

theorem right_moments (s : ℝ) (hb : 1 < b) :
    HC s b = variance s + (1-s)*b/2 ∧ HH s b = 2*variance s+b^2 := by
  rw [HC_eq,HH_eq]
  simp only [relu,max_eq_right (show 0 ≤ 1+b by linarith),max_eq_right (show 0 ≤ b by linarith),
    max_eq_right (show 0 ≤ b-1 by linarith)]
  unfold variance
  constructor <;> ring

theorem right_gain (hs : 0 < s) (hs' : s < 1) (hb : 1 < b) :
    0 < HH s b ∧ HC s b ^ 2 / HH s b < gain s 1 := by
  have hq := sub_pos.mpr hs'
  have hr := sub_pos.mpr hb
  obtain ⟨hC,hH⟩ := right_moments s hb
  have hHpos : 0 < HH s b := by rw [hH]; unfold variance; positivity
  refine ⟨hHpos,?_⟩
  unfold gain
  rw [div_lt_div_iff₀ hHpos (H_pos hs hs' (right_mem_Icc.mpr zero_le_one)), ← sub_pos]
  have he : C s 1 ^ 2 * HH s b - HC s b ^ 2 * H s 1 =
      (b-1)*(1-s)^2*(3*s+1)*(9*b*s+7*(b-1)+6*s^2+5*s)/144 := by
    rw [hC,hH]
    unfold C H variance
    ring
  have hb₀ : 0 < b := by linarith
  rw [he]
  positivity

theorem constant_gain (hs : 0 < s) (hs' : s < 1) :
    ((1-s)/2)^2 < gain s 1 := by
  have hq := sub_pos.mpr hs'
  unfold gain
  rw [lt_div_iff₀ (H_pos hs hs' (right_mem_Icc.mpr zero_le_one)), ← sub_pos]
  rw [show C s 1 ^ 2 - ((1-s)/2)^2 * H s 1 =
      (1-s)^2*(3*s+1)*(9*s+7)/144 by unfold C H variance; ring]
  positivity

theorem strict_gain (hs : 0 < s) (hs' : s < 1) (ha : a ∈ Ioo (0:ℝ) 1)
    (hk : K s a = 0) (hb : -1 < b) (hne : b ≠ a) :
    0 < HH s b ∧ HC s b ^ 2 / HH s b < gain s a := by
  by_cases h : b < 0
  · obtain ⟨hp,hg⟩ := left_gain hs hs' hb h
    exact ⟨hp,hg.trans (max_gain hs hs' ha hk (left_mem_Icc.mpr zero_le_one) ha.1.ne)⟩
  by_cases h' : 1 < b
  · obtain ⟨hp,hg⟩ := right_gain hs hs' h'
    exact ⟨hp,hg.trans (max_gain hs hs' ha hk (right_mem_Icc.mpr zero_le_one) ha.2.ne')⟩
  have hb' : b ∈ Icc (0:ℝ) 1 := ⟨not_lt.mp h,not_lt.mp h'⟩
  obtain ⟨hc,hh⟩ := moments s hb'
  rw [hc,hh]
  exact ⟨H_pos hs hs' hb',max_gain hs hs' ha hk hb' hne⟩

#print axioms strict_gain
#print axioms constant_gain

end
end MAIS.AlignmentFrontier.Tied.Pair
