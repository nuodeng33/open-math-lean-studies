module
public import GridLift
public import InactiveMass
public import GaussianFreeze
@[expose] public section

/-! Transfer the certified increment to the literal four-basin union
D ∪ E ∪ C ∪ W with L=4 and η=1/(512·9³). The measure refers to
initialization only, not a positive-probe verdict. -/
open MeasureTheory Real Set
open scoped NNReal ENNReal
noncomputable section
namespace MAIS.CoinLine.Mixed.Geometry

variable {v : ℝ≥0}

theorem lock_m (s : ℝ) : Measurable (fun q : Row => lock q s) := by
  unfold lock
  refine measurable_const.and (Measurable.and ?_ (Measurable.and ?_ (Measurable.and ?_
    (Measurable.and ?_ ?_))))
  all_goals
    apply measurableSet_setOf.mp
    first | apply measurableSet_lt | apply measurableSet_le
    all_goals (try simp only [tilt,norm₂])
    all_goals fun_prop

theorem supplement_m : MeasurableSet supplement := by
  have hp := cut_m 4 (U := fun _ _ => True) fun _ _ => measurable_const
  simp only [and_true] at hp
  have h : supplement = {q | (∃ s d, Pure 4 q s d) ∨ lock q 1 ∨ lock q (-1)} := by
    ext q
    constructor
    · rintro (hw|⟨s,hc⟩)
      · exact Or.inl hw
      · rcases hc.1 with h|h
        · exact Or.inr (Or.inl (h ▸ hc))
        · exact Or.inr (Or.inr (h ▸ hc))
    · rintro (hw|hp|hn)
      · exact Or.inl hw
      · exact Or.inr ⟨_,hp⟩
      · exact Or.inr ⟨_,hn⟩
  rw [h]
  exact (hp.or ((lock_m 1).or (lock_m (-1)))).setOf

theorem classified_m : MeasurableSet classified := (baseline_m 4).union supplement_m

theorem classified_row (hv : v ≠ 0)
    (h : Grid.Budget 0 49152 15238980008969) :
    (38721739:ℝ)/100000000 + AngleCert.gridFloor ≤ (rowLaw v).real classified := by
  obtain ⟨S,hS,hs,hh⟩ := Grid.packet_budget hv h
  have hd : Disjoint (baseline 4) S := disjoint_left.mpr fun q hq h' => (hh q h').1.2 hq
  have hsub : baseline 4 ∪ S ⊆ classified :=
    union_subset_union (by rfl) (fun q hq => (hh q hq).1.1)
  refine le_trans ?_ (measureReal_mono hsub)
  rw [measureReal_union hd hS]
  refine add_le_add (baseline_lower hv) ?_
  simpa only [AngleCert.gridFloor,Nat.cast_ofNat] using hs

def classifiedEvent (m : ℕ) : Set (Net m) := {X | ∀ i, X i ∈ classified}

theorem classified_event_m (m : ℕ) : MeasurableSet (classifiedEvent m) :=
  (Measurable.forall fun i => (measurableSet_setOf.mp classified_m).comp
    (measurable_pi_apply i)).setOf

theorem classified_mass (m : ℕ) (v : ℝ≥0) :
    (initial m v).real (classifiedEvent m) = ((rowLaw v).real classified)^m := by
  have he : classifiedEvent m = Set.pi univ (fun _ : Fin m => classified) := by
    ext q
    simp [classifiedEvent,Set.mem_pi]
  rw [he,initial,measureReal_def,Measure.pi_pi,ENNReal.toReal_prod]
  simp [measureReal_def]

theorem classified_lower (hv : v ≠ 0)
    (h : Grid.Budget 0 49152 15238980008969) :
    (194796:ℝ)/1000000 ≤ (initial 2 v).real (classifiedEvent 2) := by
  rw [classified_mass]
  exact le_trans (b := (38721739/100000000+AngleCert.gridFloor)^2)
    (by norm_num [AngleCert.gridFloor])
    (pow_le_pow_left₀ (by unfold AngleCert.gridFloor; positivity) (classified_row hv h) 2)

#print axioms classified_lower
end MAIS.CoinLine.Mixed.Geometry
