module
public import RollingFourier.ProposalProcess

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open MeasureTheory ProbabilityTheory Finset
noncomputable section
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

omit [Fintype A] [MeasurableSingletonClass A] in
/-- The actual finite prefix of the pre-supplied iid stream has exactly
the finite iid product law used for occupancy, multiplicity, Fourier
and merge estimates. This puts every check on the same probability
space as the stopped pair count. -/
theorem infinite_prefix_map (p : PMF A) (N : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => p.toMeasure)).map
      (fun ω (i : Fin N) => ω i.val) = Measure.pi (fun _ : Fin N => p.toMeasure) := by
  let μ := Measure.infinitePi (fun _ : ℕ => p.toMeasure)
  have hInd : iIndepFun (fun (i : ℕ) (ω : ℕ → A) => ω i) μ :=
    iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)
  have h := (hInd.precomp Fin.val_injective).map_fun_eq_pi_map
    (fun i : Fin N => (measurable_pi_apply i.val).aemeasurable)
  change μ.map (fun ω (i : Fin N) => ω i.val) = _
  rw [h]
  congr
  funext i
  exact Measure.infinitePi_map_eval (fun _ : ℕ => p.toMeasure) i.val

/-- Any bad event on a finite prefix has the very same probability
when viewed on the common pre-supplied stream. In particular, the
joint checks in the paper do not require independence of the events. -/
theorem infinite_prefix_event (p : PMF A) (N : ℕ) (E : Set (Fin N → A)) :
    (Measure.infinitePi (fun _ : ℕ => p.toMeasure)).real
      ((fun ω (i : Fin N) => ω i.val) ⁻¹' E) =
      (Measure.pi (fun _ : Fin N => p.toMeasure)).real E := by
  rw [measureReal_def,← Measure.map_apply (Measurable.of_eval fun i => measurable_pi_apply i.val)
    (Set.toFinite _).measurableSet,infinite_prefix_map,measureReal_def]

end
end MultiplicationBudget.RollingFourier
