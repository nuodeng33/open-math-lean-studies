module

public import EventTests

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ProbabilityTheory
open scoped NNReal RealInnerProductSpace
namespace Dictionary

variable {n m : ℕ} {v : ℝ≥0} {lam : ℝ} {μ : Measure (Ambient n)}


namespace Sparse

scoped instance supportMeas (m : ℕ) : MeasurableSpace (Finset (Fin m)) := ⊤
scoped instance supportSingle (m : ℕ) : MeasurableSingletonClass (Finset (Fin m)) :=
  ⟨fun _ => trivial⟩

abbrev Sample (m : ℕ) := Finset (Fin m) × Code m

variable {V U : Dict (Ambient n) m} {π : Measure (Finset (Fin m))} {ν : Measure ℝ}
    [IsProbabilityMeasure π] [IsProbabilityMeasure ν]

/-- The full iid table is sampled independently of the support.
    Unused entries are integrated out; no restriction on the support size is needed. -/
def joint (π : Measure (Finset (Fin m))) (ν : Measure ℝ) : Measure (Sample m) :=
  π.prod (Measure.pi fun _ => ν)

instance : IsProbabilityMeasure (joint π ν) := by unfold joint; infer_instance

def signal (V : Dict (Ambient n) m) (ω : Sample m) :=
  ∑ i ∈ ω.1, ω.2 i • (V i:Ambient n)

def law (V : Dict (Ambient n) m) (π : Measure (Finset (Fin m))) (ν : Measure ℝ) :=
  (joint π ν).map (signal V)

theorem signal_meas (V : Dict (Ambient n) m) : Measurable (signal V) := by
  have he : signal V = fun ω : Sample m =>
      ∑ i, if i ∈ ω.1 then ω.2 i • (V i:Ambient n) else 0 := by
    funext ω
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
    rfl
  rw [he]
  apply Finset.measurable_sum
  intro i _
  have hm : MeasurableSet {ω : Sample m | i ∈ ω.1} :=
    measurable_fst (Set.toFinite {S : Finset (Fin m) | i ∈ S}).measurableSet
  exact Measurable.ite hm (((measurable_pi_apply i).comp measurable_snd).smul measurable_const)
    measurable_const

instance : IsProbabilityMeasure (law V π ν) :=
  ⟨by rw [law, Measure.map_apply (signal_meas _) MeasurableSet.univ, preimage_univ, measure_univ]⟩

theorem signal_bound (ω : Sample m) (V : Dict (Ambient n) m) :
    ‖signal V ω‖^2 ≤ m * ∑ i, ω.2 i ^ 2 := by
  have hx : ‖signal V ω‖ ≤ ∑ i, |ω.2 i| := by
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_smul,unit_norm,mul_one,Real.norm_eq_abs]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => abs_nonneg _)
  refine (pow_le_pow_left₀ (norm_nonneg _) hx 2).trans ?_
  simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1:ℝ)) fun i => |ω.2 i|

theorem signal_moment (V : Dict (Ambient n) m) (π : Measure (Finset (Fin m)))
    [IsProbabilityMeasure π] (hν : Integrable (fun x => x^2) ν) : Moment (law V π ν) := by
  have he (i : Fin m) : MeasurePreserving (fun ω : Sample m => ω.2 i) (joint π ν) ν :=
    (measurePreserving_eval (fun _ : Fin m => ν) i).comp measurePreserving_snd
  have hi (i : Fin m) (_ : i ∈ Finset.univ) :
      Integrable (fun ω : Sample m => ω.2 i ^ 2) (joint π ν) :=
    ((he i).integrable_comp hν.aestronglyMeasurable).mpr hν
  have hm : Measurable fun x : Ambient n => ‖x‖^2 := by fun_prop
  have hg : Integrable (fun ω : Sample m => m * ∑ i, ω.2 i ^ 2) (joint π ν) :=
    (integrable_finsetSum _ hi).const_mul _
  apply (integrable_map_measure hm.aestronglyMeasurable (signal_meas V).aemeasurable).mpr
  exact hg.mono' ((hm.comp (signal_meas V)).aestronglyMeasurable)
    (Eventually.of_forall fun ω => by
      simp only [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ‖signal V ω‖)]
      exact signal_bound ω V)

def select (S : Finset (Fin m)) (I : Set ℝ) : Set (Sample m) :=
  {S} ×ˢ (univ.pi fun i : Fin m => if i ∈ S then I else univ)

theorem select_meas (S : Finset (Fin m)) {I : Set ℝ} (hI : MeasurableSet I) :
    MeasurableSet (select S I) := by
  refine (measurableSet_singleton S).prod (MeasurableSet.univ_pi (fun i => ?_))
  split <;> simp [hI]

theorem select_mass (π : Measure (Finset (Fin m))) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (S : Finset (Fin m)) (I : Set ℝ) :
    (joint π ν).real (select S I) = π.real {S} * ν.real I ^ S.card := by
  rw [joint,select,measureReal_prod_prod,Measure.real_def (Measure.pi _),
      Measure.pi_pi,ENNReal.toReal_prod]
  have he (i : Fin m) : (ν (if i ∈ S then I else univ)).toReal =
      (if i ∈ S then ν.real I else 1) := by split <;> simp [Measure.real_def]
  simp_rw [he]
  rw [← Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.prod_const]

theorem selected {ω : Sample m} {S : Finset (Fin m)} {I : Set ℝ}
    (hw : ω ∈ select S I) (i : Fin m) (hi : i ∈ S) : ω.2 i ∈ I := by
  have h := hw.2 i (mem_univ _)
  simpa [hi] using h

#print axioms signal_moment
#print axioms select_mass
end Sparse
end Dictionary
