import FirstPoleAxisScale
import FirstPoleAxisInputs
import FirstPoleAxisFixed

/-! Normalize in the valued field before reducing the rows.
The two normalized choices cover every hidden direction. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000


variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K}

namespace Tangent
theorem normalized_axis (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    (h4 : A.valuation ((AffineB.twelfth x.val).coeff 4)≤1)
    {c : K} (hd : A.valuation c≤1) (hz : (freeFactor x.val c).coeff 0=0)
    (hi : 1<A.valuation ((origInput x.val).c-c))
    (hs : freeScale A.valuation x<1) (large : A.valuation (parameter K)<freeScale A.valuation x) :
    let T := freeFactor x.val c
    let Y := AffineB.F x.val
    let V := vOf Y T
    let L := lOf Y T
    ∃ ω : K, ω≠0 ∧ A.valuation ω=freeScale A.valuation x ∧
      (view A ω V 5= -2 ∨ view A ω V 5=0 ∧ view A ω L 5=1) := by
  intro T Y V L
  let : CharZero (ResidueField A) := residual_charZero hc
  obtain ⟨α,an,ae,_⟩ := free_representative A.valuation x
  obtain ⟨_,_,va,_,la,_,_⟩ := freeFactor_grades hc x ht h4 hd ae
  obtain ⟨ω,wn,we,choice⟩ := change_scale hc an
    ((va 5).2 (by decide)) ((la 5).2 (by decide))
  have e := we.trans ae
  refine ⟨ω,wn,e,?_⟩
  change red A (V.coeff 5/ω)= -2 ∨
    red A (V.coeff 5/ω)=0 ∧ (red A (L.coeff 5/ω)=1 ∨ red A (L.coeff 5/ω)=0) at choice
  rw [view,view,layer_odd _ _ (by decide : 5%2=1),layer_odd _ _ (by decide : 5%2=1)]
  rcases choice with a|⟨b,g|g⟩
  · exact Or.inl a
  · exact Or.inr ⟨b,g⟩
  obtain ⟨z,_,_,_,_,_,d,_,h,_⟩ := axis_input hc x ht h4 hd hz hi wn e
    (e.trans_lt hs) (large.trans_eq e.symm)
  have k := z.nontrivial
  rw [d,h,shadow_coeff,shadow_coeff,view,view,
    layer_odd _ _ (by decide : (2*2+1)%2=1),
    layer_odd _ _ (by decide : (2*2+1)%2=1)] at k
  exact False.elim (k.elim (fun a => a b) (fun a => a g))

#print axioms normalized_axis
end Tangent
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
