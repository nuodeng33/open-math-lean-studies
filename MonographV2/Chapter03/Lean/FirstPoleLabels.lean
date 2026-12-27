import FirstPoleZ

/-! Consequences of the three low pivots for transcendence degree.
The normalization leaves the two original independent shifts free. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2050000
set_option maxRecDepth 23500

variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} [CharZero (ResidueField A)]
    {D : IntermediateField ℚ (ResidueField A)}

theorem recover_labels (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    (h4 : A.valuation ((AffineB.twelfth x.val).coeff 4)≤1)
    (pole : 1 < size A.valuation (origInput x.val).s (origInput x.val).r)
    (a : ∀ j, j≤6 → view A (parameter K) (secV (AffineB.F x.val) (origInput x.val)) j∈D)
    (b : ∀ j, j=0 ∨ j=2 → view A (parameter K) (secW (AffineB.F x.val) (origInput x.val)) j∈D)
    (c : ∀ j, j=1 ∨ j=2 → view A (parameter K)
      (lOf (AffineB.F x.val) (sectionT (AffineB.F x.val) (origInput x.val))) j∈D)
    (t : red A (origInput x.val).t∈D)
    (p : ∀ j, j=6 ∨ j=7 ∨ j=8 ∨ j=11 → view A (parameter K)
      (pOf (AffineB.F x.val) (sectionT (AffineB.F x.val) (origInput x.val))) j∈D)
    (q : ∀ j, j=0 ∨ j=2 → view A (parameter K)
      (pOf (AffineB.F x.val) (sectionT (AffineB.F x.val) (origInput x.val))) j∈D)
    (res : ∀ j, j≤11 → view A (parameter K)
      (AffineB.F x.val %ₘ sectionT (AffineB.F x.val) (origInput x.val)) j∈D)
    (lz : let w := origInput x.val
          let Y := AffineB.F x.val
          let T := sectionT Y w
          let z := scaledSlot A (parameter K) w.s (lOf Y T) (pOf Y T)
          z 6∈D ∧ z 5∈D ∧ z 3∈D) :
    tracked A (parameter K) D (AffineB.F x.val) := by
  obtain ⟨_,p5,a6,a5,a3⟩ := cut_elimination hc x ht h4 pole a b c t p
  obtain ⟨z6,z5,z3⟩ := lz
  have p4 := a6.mp z6
  have p3 := a5.mp z5
  have p1 := (a3 p3).mp z3
  apply coefficient_test hc x ht h4 pole (D:=D)
  refine ⟨a,b,c,?_,res⟩
  intro i hi
  rcases (show (i=6 ∨ i=7 ∨ i=8 ∨ i=11) ∨ (i=0 ∨ i=2) ∨ i=1 ∨ i=3 ∨ i=4 ∨ i=5 by omega)
    with g|g|rfl|rfl|rfl|rfl
  · exact p _ g
  · exact q _ g
  · exact p1
  · exact p3
  · exact p4
  · exact p5

#print axioms recover_labels
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
