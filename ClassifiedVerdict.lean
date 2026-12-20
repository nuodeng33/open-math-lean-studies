module
public import MixTerminal
public import StrictUnion
@[expose] public section

/-! The lower bound concerns the mass on which the binary limit is
classified, not the value of the positive-probe probability. -/
open MeasureTheory Real Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace MAIS.CoinLine.Mixed.Geometry

theorem strict_decides {ε η : ℝ} {m : ℕ} {S : Net m}
    (h : S ∈ strictEvent m) (v : Regime 4 ε η) : Decides 4 (evolve 4 ε η S) := by
  apply classified_decides v
  intro j
  rcases h j with hh | hd | hs
  · exact .inl (.inl (fun i => (hh i).le))
  · exact .inl (.inr hd)
  · exact .inr hs

theorem classified_width_two {v : ℝ≥0} (hv : v ≠ 0) {ε η : ℝ}
    (he : 0 < ε) (hu : ε ≤ 1) (hp : 0 < η) (hs : η ≤ 1/(512*9^3)) :
    (194796:ℝ)/1000000 ≤ (initial 2 v).real {S : Net 2 |
       S ∈ strictEvent 2 ∧ ((∀ᶠ n in atTop, 0 < f (evolve 4 ε η S n) (probe 4)) ∨
                            (∀ᶠ n in atTop, f (evolve 4 ε η S n) (probe 4) ≤ 0))} := by
  have vh : Regime 4 ε η := by
    refine ⟨⟨by decide,he,hu,hp,?_⟩,le_rfl,?_⟩ <;> norm_num [B] at * <;> linarith
  change _ ≤ (initial 2 v).real {S | S ∈ strictEvent 2 ∧ Decides 4 (evolve 4 ε η S)}
  rw [show {S | S ∈ strictEvent 2 ∧ Decides 4 (evolve 4 ε η S)} = strictEvent 2 from
    Set.ext fun _ => and_iff_left_of_imp (fun h => strict_decides h vh)]
  exact strict_lower hv

#print axioms classified_width_two

end MAIS.CoinLine.Mixed.Geometry
