module

public import TiltCone
public import TiltTail

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ProbabilityTheory
open scoped NNReal RealInnerProductSpace
namespace Dictionary

variable {n m : ℕ} {v : ℝ≥0} {lam : ℝ} {μ : Measure (Ambient n)}


namespace Tilt
open Trials Metric

open scoped Sparse

def coins := Table.law (fun _ : Fin 2 => (1/((2 : ℕ) : ℝ):ℝ))
instance : IsProbabilityMeasure coins := Table.law_prob (fun _ => by norm_num)
    (by norm_num [Fin.sum_univ_two])

def events : Measure (Finset (Fin 2)) := coins.map (fun i => {i})
instance : IsProbabilityMeasure events := by
  unfold events
  infer_instance

def base : Measure E := coins.map fun i => (truth i:E)
instance : IsProbabilityMeasure base := by
  unfold base
  infer_instance

theorem physical : Sparse.law truth events (Measure.dirac 1) = base := by
  rw [Sparse.ones_law,events,Measure.map_map (measurable_of_countable _)
    (measurable_of_countable _)]
  simp [base,Function.comp_def]

def slice (lam : ℝ) (v : ℝ≥0) (W : Dict E 2) (i : Fin 2) :=
  ∫ z, loss lam ((truth i:E)+Ξ z) W ∂iid 2 v

theorem average (hl : 0 < lam) (v : ℝ≥0) (W : Dict E 2) :
    objective lam (noisy base v) W = (slice lam v W 0 + slice lam v W 1)/2 := by
  have hm : Moment base := discrete_moment _ _
  have h := (combine_continuous 2).measurable.aemeasurable (μ := base.prod (iid 2 v))
  have hi := (integrable_map_measure (loss_datum W hl).aestronglyMeasurable h).mp
    (integrable_loss hl (noisy_moment hm v) W)
  have he : objective lam (noisy base v) W =
      ∫ x, ∫ z, loss lam (x+Ξ z) W ∂iid 2 v ∂base :=
    (integral_map h (loss_datum W hl).aestronglyMeasurable).trans (integral_prod _ hi)
  have hp : ∀ i : Fin 2, coins.real {i} = 1/2 :=
    Table.real_point (w:=fun _ : Fin 2 => 1/2) (fun _ => by norm_num)
  have hm' : AEStronglyMeasurable (fun x : E => ∫ z, loss lam (x+Ξ z) W ∂iid 2 v) base :=
    hi.integral_prod_left.aestronglyMeasurable
  rw [he,base,integral_map (measurable_of_countable _).aemeasurable
    hm', integral_fintype Integrable.of_finite,
    Fin.sum_univ_two,hp,hp]
  change (1/2:ℝ) * slice lam v W 0 + 1/2 * slice lam v W 1 = _
  ring

theorem slice_bound (hl : 0 < lam) (i : Fin 2) (z : N) (W : Dict E 2) :
    loss lam ((truth i:E)+Ξ z) W ≤ 1+‖Ξ z‖^2 := by
  apply le_trans (loss_le_zero hl)
  have h := norm_add_le (truth i:E) (Ξ z)
  rw [unit_norm] at h
  nlinarith [sq_nonneg (‖Ξ z‖-1),norm_nonneg ((truth i:E)+Ξ z)]

theorem slice_int (hl : 0 < lam) (v : ℝ≥0) (i : Fin 2) (W : Dict E 2) :
    Integrable (fun z => loss lam ((truth i:E)+Ξ z) W) (iid 2 v) := by
  have hi : Integrable (fun z => 1 + ‖Ξ z‖^2) (iid 2 v) :=
    (integrable_const _).add (gaussian_moment 2 v).1
  have hc : Continuous (fun z => loss lam ((truth i:E)+Ξ z) W) :=
    (loss_datum W hl).comp (by unfold Ξ; fun_prop)
  apply hi.mono' hc.aestronglyMeasurable
  exact Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs,abs_of_nonneg (loss_nonneg hl)]
    exact slice_bound hl i z W

theorem upper_slice (hl : 0 < lam) (hv : 0 < (v:ℝ)) (i : Fin 2) :
    slice lam v C i ≤ lam * 6 + (5/4+2*v)*Real.exp (-1/(8*v)) := by
  have hi : Integrable (fun z => 1 + ‖Ξ z‖^2) (iid 2 v) :=
    (integrable_const _).add (gaussian_moment 2 v).1
  have hhalf : (1/((2 : ℕ) : ℝ) : ℝ) = 1/2 := by norm_num
  have hm : MeasurableSet {z : N | 1/2 < ‖Ξ z‖} := by
    apply measurableSet_lt measurable_const; unfold Ξ; fun_prop
  have ht : Integrable (fun z => tail ‖Ξ z‖) (iid 2 v) := by
    convert hi.indicator hm using 1
    funext z
    simp only [tail, hhalf, Set.indicator, Set.mem_Ioi, Set.mem_setOf_eq]
  refine (integral_mono (slice_int hl v i C) ((integrable_const (lam*6)).add ht) ?_).trans_eq ?_
  · intro z
    simp only [Pi.add_apply,tail,hhalf]
    by_cases h : 1/2 < ‖Ξ z‖
    · rw [indicator_of_mem (mem_Ioi.mpr h)]
      linarith [slice_bound hl i z C]
    rw [indicator_of_notMem (show ‖Ξ z‖ ∉ Ioi (1/2:ℝ) from h),add_zero]
    exact cmp_cost hl i (le_of_not_gt h)
  change (∫ z, lam*6 + tail ‖Ξ z‖ ∂iid 2 v) = _
  rw [integral_add (integrable_const _) ht,tail_integral hv]
  simp

#print axioms average
#print axioms upper_slice
end Tilt
end Dictionary
