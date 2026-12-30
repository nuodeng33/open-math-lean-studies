import BalanceLimit
import LiftWeights

namespace EdgeAssembly
open Metric StructureCompetition SharedLift Finset
open scoped RealInnerProductSpace
noncomputable section
universe u v
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T : Type*} [Fintype T]

def inside (q : T → E) (x : E) : Prop :=
  ∃ r : T → ℝ, (∀ i, 0 < r i) ∧ (∑ i, r i = 1) ∧ (∑ i, r i • q i) = x

theorem ordinary {q : T → E} {x : E} (h : x ∈ convexHull ℝ (Set.range q)) :
    ∃ r : T → ℝ, (∀ i, 0 ≤ r i) ∧ (∑ i, r i = 1) ∧ (∑ i, r i • q i) = x := by
  classical
  rw [convexHull_range_eq_exists_affineCombination] at h
  obtain ⟨S,r,hr,hs,he⟩ := h
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hs] at he
  refine ⟨fun e => if e ∈ S then r e else 0,?_,?_,?_⟩
  · intro e
    change 0 ≤ if e ∈ S then r e else 0
    split
    · exact hr _ ‹e ∈ S›
    · exact le_rfl
  · simpa only [sum_ite_mem,univ_inter] using hs
  · simp only [ite_smul,zero_smul,sum_ite_mem,univ_inter]
    exact he

theorem largerBall {q : T → E} {x : E} {r : ℝ}
    (hb : closedBall (0:E) r ⊆ convexHull ℝ (Set.range q)) (hx : ‖x‖ < r) :
    inside q x := by
  have h := hb (mem_closedBall_zero_iff.mpr hx.le)
  obtain ⟨_,_,he,_⟩ := ordinary h
  have ht : Nonempty T := by
    by_contra! hne
    simp at he
  let w (_ : T) := (Fintype.card T : ℝ)⁻¹
  have hw (i : T) : 0 < w i := by unfold w; positivity
  have hw0 : ∑ i, w i = 1 := by simp [w]
  let y := ∑ i, w i • q i
  let f (d : ℝ) := (1+d) • x - d • y
  have hf : Continuous f := ((continuous_const.add continuous_id).smul continuous_const).sub
    (continuous_id.smul continuous_const)
  obtain ⟨d,hd,hd'⟩ :=
    ((hf.norm.tendsto 0).eventually_lt_const (show ‖f 0‖ < r by simpa [f] using hx)).exists_gt
  obtain ⟨p,hp,h1,hq⟩ := ordinary (hb (mem_closedBall_zero_iff.mpr hd'.le))
  refine ⟨fun i => (p i+d*w i)/(1+d),?_,?_,?_⟩
  · intro i
    exact div_pos (add_pos_of_nonneg_of_pos (hp i) (mul_pos hd (hw i))) (by positivity)
  · rw [←sum_div,sum_add_distrib,←mul_sum,h1,hw0,mul_one,div_self (by positivity)]
  · have hh : (∑ i, ((p i+d*w i)/(1+d)) • q i) = (1+d)⁻¹ • (f d + d • y) := by
      rw [←hq]
      simp only [y,div_eq_inv_mul,←smul_smul,add_smul,smul_add,sum_add_distrib,smul_sum]
    rw [hh]
    unfold f
    rw [sub_add_cancel,inv_smul_smul₀ (by positivity : (1+d:ℝ) ≠ 0)]

end
end EdgeAssembly
