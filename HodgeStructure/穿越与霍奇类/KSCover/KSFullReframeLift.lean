import KSFullDeckEndpoints

namespace KSReframe
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSSeed KSLocal KSCov
open KSDeck (Key Slot V Γ)

variable (L : LatticeMap)

def correction (x : Pair) := KSDeck.step L (x,KSSeed.offset x)

theorem correctionValue (x : Pair) :
    (correction L x).A = L.pull (KSSeed.offset x) x := rfl

theorem correctionPlus (a : Period) (x : Pair) :
    (correction L (x+displacement a)).A * L.pull a x = (correction L x).A := by
  rw [correctionValue,correctionValue,←L.pullPlus,KSSeed.offsetAdd]

theorem pairCharge (x : Pair) :
    KSHol.twistIndex (quotient x) = KSSeed.offset x + KSSeed.offset (-x) := by
  apply displacementInjective
  rw [KSHol.charge,displace,offsetVal,offsetVal,map_neg]
  unfold KSHol.frame
  abel

theorem reverseFrame (x : Pair) :
    KSHol.flip L (quotient x) * (correction L (-x)).A =
       (correction L x).A * L.inversion (-x) := by
  let a := KSSeed.offset (-x)
  let b := KSSeed.offset x
  have k : -x+displacement a = KSHol.frame (-(quotient x)) := by
    rw [←map_neg]
    unfold KSHol.frame a
    rw [offsetVal]
    abel
  have e := L.reversePull a (-x)
  rw [k,neg_neg] at e
  have p := L.pullPlus (b+a) (-a) x
  have d : displacement (-a) = -displacement a := map_neg KSDeck.holonomy _
  rw [add_neg_cancel_right,d,show x+ -displacement a = -KSHol.frame (-(quotient x)) by
    rw [←k];abel] at p
  rw [KSHol.flip,KSHol.lift,pairCharge,correctionValue,correctionValue,mul_assoc]
  change L.pull (b+a) _ * (L.inversion _ * L.pull a (-x)) = L.pull b x * _
  rw [e,←mul_assoc,←p]

def seed : Reflection Pair (Fin 2) ℂ where
  θ x := L.inversion (-x)
  coherence x := by rw [neg_neg,L.reverseTwice]

def canonical : Reflection Surface (Fin 2) ℂ where
  θ := KSHol.flip L
  coherence := KSHol.twice L

def restriction {T W : Type} [AddCommGroup T] [AddCommGroup W] (f : T →+ W)
    (U : Reflection W (Fin 2) ℂ) : Reflection T (Fin 2) ℂ where
  θ x := U.θ (f x)
  coherence x := by rw [map_neg,U.coherence]

theorem replaced :
    KSCov.replace (seed L) (correction L) = restriction quotient (canonical L) := by
  have p : (KSCov.replace (seed L) (correction L)).θ =
      (restriction quotient (canonical L)).θ := by
    funext x
    rw [←KSCov.reverse,Change.value]
    change (correction L x).A * L.inversion (-x) * (correction L (-x)).B =
      KSHol.flip L (quotient x)
    rw [←reverseFrame,mul_assoc,Change.right,mul_one]
  exact (Reflection.mk.injEq _ _ _ _).mpr p

end
end KSReframe