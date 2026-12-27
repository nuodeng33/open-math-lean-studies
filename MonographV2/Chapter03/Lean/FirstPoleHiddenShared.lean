import FirstPolePoleCases
import FirstPoleTermPlane

/-! The comparison of the scaled constant and quartic corrections
can now use the bounded original octic. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 20000


variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K}

theorem finite_beta (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    (h4 : A.valuation ((AffineB.twelfth x.val).coeff 4)≤1)
    (hu : freeScale A.valuation x ≤ A.valuation (parameter K)) :
    A.valuation (beta x.val)≤1 := by
  have two : A.valuation 2=1 := by simpa using hc.integer_unit 2 (by decide)
  have h := (visible_upper hc x ht h4 hu).2
  exact A.valuation.map_sub_le h (Six.times_bounded A.valuation two.le h4)

theorem graded_octic (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    (h4 : A.valuation ((AffineB.twelfth x.val).coeff 4)≤1)
    (hu : freeScale A.valuation x ≤ A.valuation (parameter K))
    {d : K} (hd : A.valuation d≤1) :
    let g := parityGrade A.valuation (A.valuation (parameter K))
    let T := freeFactor x.val d
    let Y := AffineB.F x.val
    let U := wbar (vOf Y T) (wOf Y T)
    g.Good (AffineB.octic x.val) ∧ g.Good U ∧ g.Good T ∧
    g.Good (wOf Y T) ∧ g.Good (Y%ₘT) := by
  intro g T Y U
  let w := origInput x.val
  have eq : A.valuation (parameter K)=freeScale A.valuation x :=
    le_antisymm (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)) hu
  obtain ⟨t,y,v,m,_,_,r⟩ := freeFactor_grades hc x ht h4 hd eq
  obtain ⟨_,_,_,_,u⟩ := graded_four g (AffineB.F_top _) (freeFactor_center x.val d) y t v m
  have hx : g.pure 0 w.x := ⟨(visible_upper hc x ht h4 hu).1,fun i => False.elim (by omega)⟩
  have hb : g.pure 0 (beta x.val) := ⟨finite_beta hc x ht h4 hu,fun i => False.elim (by omega)⟩
  have q : vOf Y T-AffineB.octic x.val=C w.x*U+C (beta x.val) := free_octic x.val d
  refine ⟨?_,u,t,m,r⟩
  have e : g.Good (vOf Y T-(C w.x*U+C (beta x.val))) :=
    g.good_sub v (g.good_add (g.good_mul (g.constant hx) u) (g.constant hb))
  rwa [←q,sub_sub_cancel] at e

#print axioms finite_beta
#print axioms graded_octic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
