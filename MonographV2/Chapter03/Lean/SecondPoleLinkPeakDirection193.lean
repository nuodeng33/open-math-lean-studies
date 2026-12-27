import SecondPoleLinkPeakDirectionCorners
import SecondPoleLinkPeakDirectionBounded
import NW193T.Final

/-! The packed affine certificate has the original order d,x,f,u,t,s,c,r,g,w,b.
The marked chart reads the last coordinates as w,b,g,r. The affine comparison
performs that permutation before using the four vanishing statements. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection
open MultiplicationBudget.BReflection.TransferWide.System193
open MF25.ReflectionSixthPacket.RatJet IsLocalRing
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 54000

theorem axis193 : AxisExcluded := by
  intro K _ _ x h
  apply obstruction193 x
  rw [Review193.exact_input]
  exact h

theorem affine193 {K : Type} [Field K] [CharP K 31] [Algebra (ZMod 31) K]
    (x : Fin 11 → K) (h : ∀ i, Balanced.evalTerms (polys i) x=0) :
    x 7=0 ∧ x 8=0 ∧ x 9=0 ∧ x 10=0 :=
  affine axis193 x h

theorem main_reject193 {K : Type} [Field K] [CharP K 31]
    {x : Fin 11 → K} {o : Fin 4} (h : Marked ⟨0,none,false,false,o⟩ x) : False :=
  main_reject axis193 h

theorem pole_of_equations193 {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    [Algebra ℚ K] (V : Valuation K Γ) [CharP (ResidueField V.valuationSubring) 31]
    (x : ℕ → K) (h : ∀ i, evalR 42 x (equations i)=0)
    (live : x 7≠0 ∨ x 8≠0 ∨ x 9≠0) :
    ∃ i : Fin 11, i.val<7 ∧ 1<V (x i.val) :=
  pole_of_equations axis193 V x h live

#print axioms axis193
#print axioms affine193
#print axioms main_reject193
#print axioms pole_of_equations193
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
