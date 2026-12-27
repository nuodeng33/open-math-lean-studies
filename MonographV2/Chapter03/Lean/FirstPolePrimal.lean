import FirstPoleJointVanish
import FirstPoleNonzero

/-! Transfer the projected rows to the two first-order models.
For a constant pole the projected quotient, including its odd
component, vanishes at the common scale. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 25500

variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {ω : K}

theorem visible_remainder (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    (h4 : A.valuation ((AffineB.twelfth x.val).coeff 4)≤1)
    (hd : A.valuation (origInput x.val).c≤1) (hn : ω≠0) (he : A.valuation ω=freeScale A.valuation x)
    (hs : A.valuation ω<1) :
    let T := AffineB.twelfth x.val
    let Y := AffineB.F x.val
    projectedAt A ω (vOf Y T) (Y%ₘT) := by
  let w := origInput x.val
  have g := freeFactor_grades hc x ht h4 hd he
  dsimp only at g
  rw [freeFactor_actual] at g
  obtain ⟨_,_,v,_,_,_,r⟩ := g
  apply projected_of_layer hn hs v r
  intro i hi
  have z := cut_free_actual x.val w.c i hi
  dsimp only [w] at z
  rw [freeFactor_actual] at z
  rw [z,layer_zero]

theorem pole_quotient (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    (h4 : A.valuation ((AffineB.twelfth x.val).coeff 4)≤1)
    {d : K} (hd : A.valuation d≤1) (hn : ω≠0) (he : A.valuation ω=freeScale A.valuation x)
    (hs : A.valuation ω<1) (hpole : 1 < A.valuation ((origInput x.val).c-d)) :
    let T := freeFactor x.val d
    let Y := AffineB.F x.val
    projectedAt A ω (vOf Y T) (pOf Y T) := by
  let T := freeFactor x.val d
  let Y := AffineB.F x.val
  let V := vOf Y T
  let P := pOf Y T
  let R := Y%ₘT
  let c := (origInput x.val).c-d
  obtain ⟨_,_,v,_,_,p,r⟩ := freeFactor_grades hc x ht h4 hd he
  apply projected_of_layer hn hs v p
  intro i hi
  have z : c * cut V i P = cut V i R := cut_constant_equation x.val d i hi
  have b : A.valuation (c*(cut V i P/ω^(i%2)))≤1 := by
    rw [←mul_div_assoc,z]
    exact rescale_le hn (pure_cut v r i)
  exact (reads.of_lt (tiny_factor zero_lt_one hpole b)).2

theorem target_hidden_division (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    (h4 : A.valuation ((AffineB.twelfth x.val).coeff 4)≤1)
    (hd : A.valuation (origInput x.val).c≤1) (hn : ω≠0) (he : A.valuation ω=freeScale A.valuation x)
    (hs : A.valuation ω<1) (large : A.valuation (parameter K)<A.valuation ω) :
    let T := AffineB.twelfth x.val
    let Y := AffineB.F x.val
    let f := shadow A ω
    f T 1≠0 ∧
    ∃ c : ResidueField A, f T 0 ∣ f T 1 * f (pOf Y T) 0 +
      C (view A ω (Y%ₘT) 8)*f (vOf Y T) 1 + C c := by
  intro T Y f
  have nz := freeFactor_nonzero hc x ht h4 hd hn he large
  have dt := freeFactor_divides hc x ht h4 hd hn he hs large
  dsimp only at dt
  rw [freeFactor_actual] at nz dt
  obtain ⟨b,hb⟩ := projected_odd (visible_remainder hc x ht h4 hd hn he hs)
  refine ⟨nz,b,?_⟩
  change f T 0 ∣ f T 1 * f (pOf Y T) 0 + f (Y%ₘT) 1 at dt
  rw [add_assoc]
  exact (show f (Y%ₘT) 1=C (view A ω (Y%ₘT) 8)*f (vOf Y T) 1+C b from hb) ▸ dt

#print axioms visible_remainder
#print axioms pole_quotient
#print axioms target_hidden_division
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
