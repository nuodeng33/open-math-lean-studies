module

public import Recruitment
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

@[expose] public section

/-! Proposition 2 for every probability law on the actual weights (so also
the Gaussian initialization). Strict positivity is used throughout, not a
no-atom assumption on the probe. -/
noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace MAIS.CoinLine
variable {L m : ℕ} {η : ℝ}

theorem measurable_gate (j : Fin m) (x : Point) :
    Measurable fun S : Net m => gate (S j).2 x := by
  unfold gate
  fun_prop

theorem measurable_f (m : ℕ) (x : Point) :
    Measurable fun S : Net m => f S x := by
  unfold f term
  apply Finset.measurable_sum
  intro j _
  exact (measurable_pi_apply j).fst.mul ((measurable_gate j x).max measurable_const)

theorem measurable_beta (m : ℕ) (i : Fin L) :
    Measurable fun S : Net m => beta S i := by
  exact measurable_const.div (measurable_const.mul
    (measurable_const.add (measurable_f m (train i)).exp))

theorem measurable_mask_sum (j : Fin m) (g : Fin L → Net m → ℝ)
    (hg : ∀ i, Measurable (g i)) :
    Measurable fun S : Net m => ∑ i ∈ mask L (S j).2, g i S := by
  simp only [mask, MAIS.O8PureMask.active, Finset.sum_filter]
  apply Finset.measurable_sum
  intro i _
  exact Measurable.ite (measurableSet_lt measurable_const (measurable_gate j (train i)))
    (hg i) measurable_const

theorem measurable_step (m L : ℕ) (η : ℝ) :
    Measurable (step L η : Net m → Net m) := by
  apply measurable_pi_iff.mpr
  intro j
  have hu : Measurable fun S : Net m => (S j).2 := (measurable_pi_apply j).snd
  have ha : Measurable fun S : Net m => (S j).1 := (measurable_pi_apply j).fst
  have hscale := (measurable_const (a := η)).mul ha
  refine Measurable.prodMk (ha.add (measurable_const.mul ?_))
    ((hu.fst.add (hscale.mul ?_)).prodMk
      ((hu.snd.fst.add (hscale.mul ?_)).prodMk (hu.snd.snd.add (hscale.mul ?_))))
  · exact measurable_mask_sum j (fun i S => beta S i * z (S j).2 i)
      (fun i => (measurable_beta m i).mul (measurable_gate j (train i)))
  · exact measurable_mask_sum j (fun i S => beta S i) (measurable_beta m)
  · exact measurable_mask_sum j (fun i S => beta S i * (train i).1)
      (fun i => (measurable_beta m i).mul measurable_const)
  · exact measurable_mask_sum j (fun i S => beta S i * (train i).2)
      (fun i => (measurable_beta m i).mul measurable_const)

theorem measurable_run (L m : ℕ) (η : ℝ) (n : ℕ) :
    Measurable fun S : Net m => run L η S n := by
  induction n with
  | zero => exact measurable_id
  | succ n ih => exact (measurable_step m L η).comp ih

def success (m L : ℕ) (η : ℝ) (n : ℕ) : Set (Net m) :=
  {S | 0 < f (run L η S n) (probe L)}

theorem success_measurable (m L : ℕ) (η : ℝ) (n : ℕ) :
    MeasurableSet (success m L η n) :=
  measurableSet_lt measurable_const ((measurable_f m (probe L)).comp (measurable_run L m η n))

theorem success_mono (m L : ℕ) (hη : 0 < η) : Monotone (success m L η) :=
  fun _ _ h S hS => lt_of_lt_of_le hS ((run_traj L η S).probe_mono hη.le h)

theorem success_union (m : ℕ) (hη : 0 < η) (hlarge : Large L η) :
    (⋃ n, success m L η n) = {S | verdict L η S} := by
  ext S
  rw [Set.mem_iUnion]
  exact one_update_iff hη hlarge S

theorem verdict_measurable (m : ℕ) (hη : 0 < η) (hlarge : Large L η) :
    MeasurableSet {S : Net m | verdict L η S} := by
  rw [← success_union m hη hlarge]
  exact MeasurableSet.iUnion (success_measurable m L η)

/-- No threshold is needed for existence of the limiting selection probability. -/
theorem selection_limit (μ : Measure (Net m)) [IsProbabilityMeasure μ]
    (L : ℕ) (hη : 0 < η) :
    Tendsto (fun n => (μ (success m L η n)).toReal) atTop
      (𝓝 (μ (⋃ n, success m L η n)).toReal) :=
  (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
    (tendsto_measure_iUnion_atTop (μ := μ) (success_mono m L hη))

/-- Xu, Finite decisions in the coin-line ReLU model, Proposition 2. -/
theorem proposition_two (μ : Measure (Net m)) [IsProbabilityMeasure μ]
    (hη : 0 < η) (hlarge : Large L η) :
    Tendsto (fun n => (μ {S | 0 < f (run L η S n) (probe L)}).toReal) atTop
      (𝓝 (μ {S | recruited L S ∨ recruited L (step L η S) ∨
        0 < f (step L η S) (probe L)}).toReal) := by
  have h := selection_limit μ L hη
  rw [success_union m hη hlarge] at h
  exact h

#print axioms success_measurable
#print axioms verdict_measurable
#print axioms selection_limit
#print axioms proposition_two
end MAIS.CoinLine
