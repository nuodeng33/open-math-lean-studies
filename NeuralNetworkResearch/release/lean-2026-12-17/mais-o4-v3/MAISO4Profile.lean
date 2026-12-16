import MAISO4SingletonGerm

/-! # Scalar minimizer for the favorable orientation of the quadratic problem -/
open scoped BigOperators Classical Topology
open Filter Set MeasureTheory
namespace MAIS.O4.Endpoint
noncomputable section
open O4FirstCap Rank SparseUniform

variable {q b z g t : ℝ}

def lag (q b : ℝ) := mean q fun x y => relu (b-x-y)
def equation (q b : ℝ) := 2*(1-q)*lag q b+q/2*(b-q)

theorem cont_lag (q : ℝ) : Continuous (lag q) := by
  unfold lag mean
  apply contE
  unfold Function.uncurry
  apply contE
  unfold Function.uncurry relu
  fun_prop

theorem lag_zero (hq : 0 ≤ q) (hu : q ≤ 1) : lag q 0 = 0 := by
  unfold lag
  refine Eq.trans ?_ (mean_const hq hu 0)
  refine integral_congr_ae ?_
  filter_upwards [coordinateLaw_ae_unit (1-q)] with x hx
  refine integral_congr_ae ?_
  filter_upwards [coordinateLaw_ae_unit (1-q)] with y hy
  exact max_eq_left (by linarith [hx.1,hy.1])

theorem lag_floor (hq : 0 ≤ q) (hu : q ≤ 1) (hb : 0 ≤ b) :
    (1-q)^2*b ≤ lag q b := by
  have hs := sub_nonneg.mpr hu
  have ht := sub_le_self (1:ℝ) hq
  have hc : Continuous (fun x => ∫ y, relu (b-x-y) ∂coordinateLaw (1-q)) := by
    apply contE
    unfold Function.uncurry relu
    fun_prop
  unfold lag mean
  rw [split_law hs ht hc,split_law hs ht (by unfold relu;fun_prop),sub_zero,
    sub_zero,show relu b = b by exact max_eq_right hb,show 1-(1-q) = q by ring]
  rw [sq,mul_assoc]
  exact le_add_of_le_of_nonneg
    (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (mul_nonneg hq (integral_nonneg fun _ => le_max_left _ _))) hs)
    (mul_nonneg hq (integral_nonneg fun _ => integral_nonneg fun _ => le_max_left _ _))

theorem profile_exists (hq : 0 < q) (hu : q < 1) :
    ∃ b, 0 < b ∧ b < q ∧ equation q b = 0 := by
  have h₁ : equation q 0 < 0 := by
    rw [equation,lag_zero hq.le hu.le]
    nlinarith
  have h₂ : 0 < equation q q := by
    have hp := lt_of_lt_of_le (show 0 < (1-q)^2*q by have hp := sub_pos.mpr hu; positivity)
      (lag_floor hq.le hu.le hq.le)
    rw [equation,sub_self,mul_zero,add_zero]
    have := sub_pos.mpr hu
    positivity
  have hc : Continuous (equation q) := by
    unfold equation
    have := cont_lag q
    fun_prop
  obtain ⟨b,⟨hl,hr⟩,h⟩ := intermediate_value_Icc hq.le
    hc.continuousOn (show 0 ∈ Icc (equation q 0) (equation q q) from ⟨h₁.le,h₂.le⟩)
  exact ⟨b,hl.lt_of_ne (by rintro rfl;linarith),hr.lt_of_ne (by rintro rfl;linarith),h⟩

def offset (q : ℝ) := if h : ∃ b, 0 < b ∧ b < q ∧ equation q b = 0 then
    Classical.choose h else 0
def height (q : ℝ) := 3*(q-offset q)/2
theorem offset_spec (hq : 0 < q) (hu : q < 1) :
    0 < offset q ∧ offset q < q ∧ equation q (offset q) = 0 := by
  rw [offset,dif_pos (profile_exists hq hu)]
  exact Classical.choose_spec (profile_exists hq hu)

theorem offset_bound (hq : 0 < q) (hu : q ≤ 1/4) : offset q ≤ q^2 := by
  obtain ⟨hb,_,he⟩ := offset_spec hq (by linarith)
  have hf := lag_floor hq.le (by linarith) hb.le
  have hs : 3/4 ≤ 1-q := by linarith
  have h₁ : 9/16*offset q ≤ lag q (offset q) :=
    le_trans (mul_le_mul_of_nonneg_right (by nlinarith) hb.le) hf
  unfold equation at he
  linarith only [mul_le_mul hs h₁ (by positivity) (by linarith : 0 ≤ 1-q),he,mul_pos hq hb,hb]

end
end MAIS.O4.Endpoint
