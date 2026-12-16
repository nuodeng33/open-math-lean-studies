import MAISO4Expansion
import Mathlib.Analysis.Complex.Trigonometric
/-! # Passage to the cosine chart, with its order-three normalization -/
open scoped BigOperators Classical Topology
open Filter Set MeasureTheory
namespace MAIS.O4.Endpoint
noncomputable section
open O4FirstCap Rank SparseUniform

def drift (u : ℝ) := (1-Real.cos u-u^2/2)/u^3

theorem drift_small : Tendsto drift small (𝓝 0) := by
  have hu : ∀ᶠ u in small, -(u*(5/96)) ≤ drift u ∧ drift u ≤ u*(5/96) := by
    filter_upwards [self_mem_nhdsWithin, tend_q.eventually (gt_mem_nhds zero_lt_one)]
      with u hp ht
    change 0 < u at hp
    have he := Real.cos_bound (x:=u) (by rw [abs_of_pos hp];exact ht.le)
    rw [abs_of_pos hp,abs_le] at he
    unfold drift
    rw [le_div_iff₀ (pow_pos hp 3),div_le_iff₀ (pow_pos hp 3)]
    constructor <;> linarith only [he.1,he.2]
  have hr : Tendsto (fun u : ℝ => u*(5/96)) small (𝓝 0) := by
    simpa using tend_q.mul_const ((5:ℝ)/96)
  have hl := hr.neg
  rw [neg_zero] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hr (hu.mono fun _ => And.left)
    (hu.mono fun _ => And.right)

def shrink (u : ℝ) := Real.sqrt (1/2+u*drift u)

theorem shrink_lim : Tendsto shrink small (𝓝 (Real.sqrt 2/2)) := by
  have he := ((tend_q.mul drift_small).const_add ((1:ℝ)/2)).sqrt
  rw [zero_mul,add_zero,show Real.sqrt (1/2)=Real.sqrt 2/2 by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [div_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt (by norm_num)]
    norm_num] at he
  exact he

theorem angular (q K : ℝ) (h : Admissible q K) :
    Tendsto (fun u => (P q (Real.cos u)-P q 1-alpha q/2*u^2)/u^3)
      small (𝓝 ((Real.sqrt 2/2)^3*beta q)) := by
  have hp : ∀ᶠ u in small, 0 < 1/2+u*drift u :=
    ((tend_q.mul drift_small).const_add ((1:ℝ)/2)).eventually
      (lt_mem_nhds (by norm_num))
  have hu : Tendsto (fun u => u*shrink u) small small := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using tend_q.mul shrink_lim,?_⟩
    filter_upwards [hp,self_mem_nhdsWithin] with u hh he
    exact mul_pos he (Real.sqrt_pos.mpr hh)
  have he := expansion h
  unfold Expansion at he
  have hf := ((shrink_lim.pow 3).mul (he.comp hu)).add (drift_small.const_mul (alpha q))
  rw [mul_zero,add_zero] at hf
  refine hf.congr' ?_
  filter_upwards [hp,self_mem_nhdsWithin] with u hh hx
  change 0 < u at hx
  have hs : 0 < shrink u := Real.sqrt_pos.mpr hh
  have hj : (u*shrink u)^2 = 1-Real.cos u := by
    rw [mul_pow,shrink,Real.sq_sqrt hh.le,drift]
    field_simp
    ring
  simp only [Function.comp_apply,hj,sub_sub_cancel,drift]
  field_simp
  ring

#print axioms angular

end
end MAIS.O4.Endpoint
