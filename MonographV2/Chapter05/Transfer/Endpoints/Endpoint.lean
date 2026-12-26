import SegmentTransfer.Full
import SegmentTransfer.TemplateDegCheck
import SegmentTransfer.AsympClose

/-! MF-25, Chapter 5 §5.11. The integer R from the placement calculation
is attained by a genuine capped program with at most m products. -/

namespace MultiplicationBudget.BudgetAsymptotics.SegmentTransfer
open Circuit Segment TemplateWitness SecondTerm AlgebraicBoundary Filter Polynomial

theorem wired_eventually : ∀ᶠ m : ℕ in atTop, Segment.Wired m := by
  filter_upwards [base_large,setup_eventually,depth_le_S_eventually] with m hm hs hd
  let i := Segment.choice m
  obtain ⟨a,b,η,p,_,hp⟩ := full_of_cert (templateCert i)
    (hs i (chosen hm).1) (templateDegOK_all i) hd
  exact wired_of_circuitData_full p rfl hp

theorem through_eventually : ∀ᶠ m : ℕ in atTop, Through m (Segment.degree m) :=
  wired_eventually.mono fun _ h => h.through

theorem real_degree_eventually : ∀ᶠ m : ℕ in atTop, Segment.degree m ≤ d m :=
  through_eventually.mono fun _ h => h.le_boundary.1

/-- The hypothesis in Segment.bound_from_wiring is discharged uniformly
at large budgets, in the original real computation model. -/
theorem bound_from_wiring :
    ∀ᶠ m : ℕ in atTop,
      ((m : ℝ)^2 - (m : ℝ)^2 / (T m + V m + 612 / 1000) ≤ d m) ∧
      ∀ p : ℝ[X], (p.natDegree : ℝ) ≤ (m : ℝ)^2 - (m : ℝ)^2 / (T m + V m + 612 / 1000) →
        ∃ n ≤ m, Computes (inputs ℝ) n p :=
  bound_of_wired_eventually wired_eventually

/-- The full integer placement is wired, with the stronger printed lower
limit and the strict margin in SEGMENT-TRANSFER. -/
theorem segment_transfer :
    (∀ᶠ m : ℕ in atTop, Segment.Wired m ∧ Through m (Segment.degree m) ∧
      Segment.degree m ≤ d m) ∧
    613/1000 ≤ liminf (fun m : ℕ =>
      (m : ℝ)^2 / ((m : ℝ)^2 - Segment.degree m) - T m - V m) atTop ∧
    61/100 < liminf (fun m : ℕ =>
      (m : ℝ)^2 / ((m : ℝ)^2 - Segment.degree m) - T m - V m) atTop := by
  refine ⟨wired_eventually.mono (fun _ hw => ⟨hw,hw.through,hw.through.le_boundary.1⟩),
    ?_, Segment.degree_liminf⟩
  simp_rw [sub_sub]
  exact Segment.degree_liminf_strong

#print axioms full_of_cert
#print axioms wired_eventually
#print axioms through_eventually
#print axioms real_degree_eventually
#print axioms bound_from_wiring
#print axioms segment_transfer

end MultiplicationBudget.BudgetAsymptotics.SegmentTransfer
