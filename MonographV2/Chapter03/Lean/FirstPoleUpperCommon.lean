import FirstPoleAngles
import FirstPoleHiddenTop

/-! A pole in the product of the slope and the constant kills just
one normalized odd coefficient. No assumption on the slope alone is
needed. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 20000


variable {K : Type} [Field K] [CharZero K]
    {A : ValuationSubring K} {ω : K}

theorem third_slot_at_product (hn : ω≠0) (x : AffineB.Labels K) (d : K)
    (hp : 1 < A.valuation (((origInput x).c-d)*(origInput x).x)) :
    let Y := AffineB.F x
    let T := freeFactor x d
    let V := vOf Y T
    let W := wOf Y T
    let v := view A ω V
    let k := view A ω W
    let g := parityGrade A.valuation (A.valuation ω)
    g.Good V → g.Good W → g.Good (Y%ₘT) →
      v 3 = v 6*k 1+v 5*k 2-2*k 2*k 1 := by
  intro Y T V W v k g v1 w1 r1
  have a : reads A (V.coeff 6) (v 6) := reads.even v1 (by decide)
  have b : reads A (V.coeff 5/ω) (v 5) := reads.odd hn v1 (by decide)
  have c : reads A (V.coeff 3/ω) (v 3) := reads.odd hn v1 (by decide)
  have h : reads A (W.coeff 2) (k 2) := reads.even w1 (by decide)
  have m : reads A (W.coeff 1/ω) (k 1) := reads.odd hn w1 (by decide)
  let H := hOf Y T/ω
  have hh : reads A H (v 3-v 6*k 1-v 5*k 2+2*k 2*k 1) := by
    rw [show H=V.coeff 3/ω-V.coeff 6*(W.coeff 1/ω)-
         V.coeff 5/ω*W.coeff 2+2*W.coeff 2*(W.coeff 1/ω) by
         unfold H hOf V W
         ring]
    exact ((c.sub (a.mul m)).sub (b.mul h)).add (h.twice.mul m)
  let α := ((origInput x).c-d)*(origInput x).x
  have e : (Y%ₘT).coeff 11=α*hOf Y T := free_eleven x d
  have hR : reads A ((Y%ₘT).coeff 11/ω) (view A ω (Y%ₘT) 11) :=
    reads.odd hn r1 (by decide)
  have b0 : A.valuation (α*H)≤1 := by
    unfold H
    rw [←mul_div_assoc,←e]
    exact hR.1
  have small := hh.2.symm.trans (reads.of_lt (tiny_factor zero_lt_one hp b0)).2
  linear_combination small

#print axioms third_slot_at_product
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
