import Mathlib.Tactic

namespace MF25.TrigonalCanonicalParity

/-- On blowing up a base point of multiplicity m, D² loses m²,
whereas D.K gains m. Their parity discrepancy is invariant. -/
theorem blowup_parity (s k m : ZMod 2) :
    (s-m^2)-(k+m)=s-k := by
  revert s k m
  decide

/-- With the canonical form supported on a boundary with two local branches,
the new exceptional divisor has order 1+u+v. -/
theorem exceptional_contribution (m u v x y : ℤ) :
    u*(x-m)+v*(y-m)+(1+u+v)*m = u*x+v*y+m := by ring

/-- Only boundary terms having two odd factors survive. -/
theorem keep_odd_factors {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (order degree : ι → ZMod 2) :
    (∑ i ∈ S, order i * degree i) =
      ((S.filter fun i => order i = 1 ∧ degree i = 1).card : ZMod 2) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    have hn : x ∉ S.filter (fun i => order i = 1 ∧ degree i = 1) :=
      fun h => hx (Finset.mem_filter.mp h).1
    rw [Finset.sum_insert hx, ih]
    have p : ∀ s : ZMod 2, s = 0 ∨ s = 1 := by decide
    rcases p (order x) with h | h <;> rcases p (degree x) with g | g <;>
      simp [Finset.filter_insert,h,g,hn,add_comm]

#print axioms blowup_parity
#print axioms exceptional_contribution
#print axioms keep_odd_factors
end MF25.TrigonalCanonicalParity
