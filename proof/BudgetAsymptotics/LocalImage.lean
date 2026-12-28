module

public import BudgetAsymptotics.Differential

@[expose] public section

namespace MultiplicationBudget.BudgetAsymptotics.Circuit
open Polynomial
noncomputable section

open Filter
open scoped Topology

variable {σ ι : Type*} [Fintype σ]

/-- Only the derivatives with the deformation coordinate held fixed
are needed. The number of controls can exceed the number of outputs. -/
def Full (e : σ) (P : ι → Param σ) : Prop :=
  ∀ y : Point ι, ∃ v : Point σ, v e = 0 ∧ linearization P v = y

theorem Full.augmented {e : σ} {P : ι → Param σ} (h : Full e P) :
    Function.Surjective
      ((ContinuousLinearMap.proj e : Point σ →L[ℝ] ℝ).prod (linearization P)) := by
  classical
  rintro ⟨t,y⟩
  let x : Point σ := Pi.single e t
  obtain ⟨v,hv,hv'⟩ := h (y - linearization P x)
  refine ⟨v+x,Prod.ext ?_ ?_⟩
  · change (v+x) e = t
    simp [hv,x]
  · change linearization P (v+x) = y
    rw [map_add,hv',sub_add_cancel]

variable [Fintype ι]

theorem Full.open_at_zero {e : σ} {P : ι → Param σ} (h : Full e P)
    (h₀ : coords P 0 = 0) :
    Set.range (fun x : Point σ => (x e, coords P x)) ∈ 𝓝 (0 : ℝ × Point ι) := by
  let D : Point σ →L[ℝ] ℝ := ContinuousLinearMap.proj e
  have hf : HasStrictFDerivAt (fun x : Point σ => (x e, coords P x))
      (D.prod (linearization P)) 0 := D.hasStrictFDerivAt.prodMk (strict_coords P)
  have ho := hf.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr h.augmented)
  rw [h₀,show (0:Point σ) e = 0 from rfl] at ho
  change Set.range _ ∈ 𝓝 ((0, 0) : ℝ × Point ι)
  rw [←ho]
  exact range_mem_map

theorem Full.fixed_nonzero {e : σ} {P : ι → Param σ} (h : Full e P)
    (h₀ : coords P 0 = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → ∀ y : Point ι, ‖y‖ < δ →
      ∃ x : Point σ, x e = t ∧ coords P x = y := by
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (h.open_at_zero h₀)
  refine ⟨δ,hδ,fun t ht y hy => ?_⟩
  have hm : (t,y) ∈ Metric.ball (0:ℝ × Point ι) δ := by
    rw [Metric.mem_ball,dist_zero_right,Prod.norm_def]
    exact max_lt ht hy
  obtain ⟨x,hx⟩ := hball hm
  exact ⟨x,congrArg Prod.fst hx, congrArg Prod.snd hx⟩

theorem Full.rescaled {e : σ} {P : ι → Param σ} (h : Full e P)
    (h₀ : coords P 0 = 0) :
    ∃ t : ℝ, 0 < t ∧ ∀ y : Point ι,
      ∃ (x : Point σ) (a : ℝ), 0 < a ∧ x e = t ∧ coords P x = a • y := by
  obtain ⟨δ,hδ,hball⟩ := h.fixed_nonzero h₀
  have ht : |δ/2| < δ := by rw [abs_of_pos (by positivity)]; linarith
  refine ⟨δ/2,by positivity,fun y => ?_⟩
  let a := δ / (1+‖y‖^2)
  have ha : 0 < a := by unfold a; positivity
  have hy : ‖a • y‖ < δ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha]
    unfold a
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left (by nlinarith [sq_nonneg (‖y‖-1/2)]) hδ
  obtain ⟨x,hx,hv⟩ := hball _ ht _ hy
  exact ⟨x,a,ha,hx,hv⟩

end
end MultiplicationBudget.BudgetAsymptotics.Circuit
