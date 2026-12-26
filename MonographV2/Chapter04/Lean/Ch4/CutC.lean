import Ch4.QuadCuts
import Ch4.FiniteTrials
import PairLaurent.Main

/-! A real finite test including every exceptional parameter at which a
quadratic loses degree or an elimination pivot vanishes. -/
namespace MultiplicationBudget.PairDecision
open PairC ABCCommon PairPrefix Polynomial
noncomputable section

def PolySix (k : ℝ → Six) := ∀ i, Poly (fun t => k t i)

variable {k : ℝ → Six}

lemma PolySix.equations (h : PolySix k) (p : Base) :
    PolyList (fun t => equations p (k t)) := by
  intro i
  have a := Poly.const
  have z := h 0
  fin_cases i
  · exact ⟨(a (-(p 2))).mul z,
      (h 1).add (((a 2).mul z).mul (a (p 5))),(h 3).neg⟩
  · exact ⟨(a (-(p 3))).mul z,
      (h 2).add (((a 2).mul z).mul (a (p 6))),(h 4).neg⟩
  exact ⟨(a (2*p 4)).mul (z.pow 2),
    ((a (-4)).mul (z.pow 2)).mul (a (p 7)),
    (((a 2).mul z).mul (h 5)).sub ((h 1).mul (h 2))⟩

lemma PolySix.degenerate (h : PolySix k) (p : Base) :
    PolyQuad (fun t => degenerate p (k t)) := by
  have a := Poly.const
  exact ⟨a _,(((a (p 3)).mul (h 3)).add ((a (p 2)).mul (h 4))).sub ((a 2).mul (h 5)),
    (h 3).mul (h 4)⟩

lemma PolySix.finiteSquare (h : PolySix k) (p : Base) :
    Cuts (fun t => finiteSquare p (k t)) := by
  have z := Poly.const 0
  exact ((z.lt (h 0)).and (h.equations p).commonTest).or
    (((h 0).eq z).and (((h 1).eq z).and (((h 2).eq z).and
      ((((h 3).eq z).and ((h 4).eq z)).or (h.degenerate p).positiveTest))))

lemma PolySix.finiteMoving (h : PolySix k) (p : Base) :
    Cuts (fun t => finiteMoving p (k t)) := by
  have z := Poly.const 0
  apply Cuts.or (h.finiteSquare p)
  apply Cuts.or
  · exact ((h 0).eq z).and ((((h 2).eq z).and ((h 4).eq z)).or
      (((h 1).eq z).and ((h 3).eq z)))
  apply Cuts.or
  · exact (Cuts.trivial _).and ((Cuts.trivial _).and (((h 0).eq z).and
      (((h 1).mul (Poly.const (p 3))).eq ((h 2).mul (Poly.const (p 2))))))
  exact (Cuts.trivial _).and ((Cuts.trivial _).and ((Cuts.trivial _).and (z.le (h 0))))

lemma moving_q (p : Base) (a : Aux) : PolySix (fun b => q p (sums p a b)) := by
  have c := Poly.const
  have u := (c (a 1)).add (Poly.id.mul (c (p 2)))
  have v := (c (a 2)).add (Poly.id.mul (c (p 3)))
  have hw (i : Fin 8) := ((c (2*a 0)).mul Poly.id).mul (c (p i))
  intro i
  fin_cases i
  · exact c (a 0^2)
  · exact (c (2*a 0)).mul u
  · exact (c (2*a 0)).mul v
  · exact ((((c 2).mul Poly.id).mul u).sub ((c (p 2)).mul (Poly.id.pow 2))).add (hw 5)
  · exact ((((c 2).mul Poly.id).mul v).sub ((c (p 3)).mul (Poly.id.pow 2))).add (hw 6)
  exact ((((c 2).mul u).mul v).sub ((c (p 4)).mul (Poly.id.pow 2))).add (hw 7)

lemma moving_trial (p : Base) (a : Aux) (N : Six) :
    PolySix (trial p a N) := by
  intro i
  exact (moving_q p a i).sub ((Poly.const 4).mul
    ((Poly.const (N i)).sub (Poly.id.mul (Poly.const (Z p i)))))

theorem cuts_C (d : Data) : Cuts (cTrial d) := by
  have c := Poly.const
  exact (((c (d.2.1 3)).eq ((c (-(d.1 4))).mul Poly.id)).and
    ((c (d.2.1 4)).eq ((c (-(d.1 7))).mul Poly.id))).and
      ((moving_trial d.1 d.2.1 d.2.2).finiteMoving d.1)

/-- All trial parameters in one complementary interval give the same
truth value. The explicit samples include the cuts themselves. -/
theorem c_samples (d : Data) :
    ∃ s : Finset ℝ, (∀ x y, SameCut s x y → (cTrial d x ↔ cTrial d y)) ∧
      (criterion d ↔ (∃ b ∈ samples s, cTrial d b) ∨ atInfinity d) := by
  obtain ⟨s,hs,he⟩ := (cuts_C d).sampling
  exact ⟨s,hs,by rw [criterion_no_auxiliary,he]⟩

theorem c_joint_finite {P D : ℝ[X]} (hp : Head 24 P) (hd : Head 8 D) :
    let d := PairCReal.recover P D
    ∃ s : Finset ℝ, (∀ x y, SameCut s x y → (cTrial d x ↔ cTrial d y)) ∧
      ((vec 24 P,vec 8 D) ∈ closure (joint 24 8 Pair12) ↔
       PairLaurent.errorC P D = 0 ∧ ((∃ b ∈ samples s, cTrial d b) ∨ atInfinity d)) := by
  obtain ⟨s,hs,h⟩ := c_samples (PairCReal.recover P D)
  exact ⟨s,hs,by rw [PairCReal.joint_iff hp hd,PairLaurent.head_C,h]⟩

#print axioms PolySix
#print axioms PolySix.equations
#print axioms PolySix.degenerate
#print axioms PolySix.finiteSquare
#print axioms PolySix.finiteMoving
#print axioms moving_q
#print axioms moving_trial
#print axioms cuts_C
#print axioms c_samples
#print axioms c_joint_finite
end
end MultiplicationBudget.PairDecision
