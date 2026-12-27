import SecondFiniteScalePolynomialGrade
import SecondFiniteScalePolynomialResidue

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial
noncomputable section
set_option maxHeartbeats 700000
variable {D K E:Type} [CommRing D] [IsDomain D] [Field K] [CommRing E]

/-- The actual direction projection as one component of a two-direction
square-zero jet. Even/odd first direction is the outer component, the
second direction is the inner constant/linear component. -/
def finiteScalePick (j:ℕ) (z:DualNumber (DualNumber E)):E:=
  match j%4 with
  | 0=>z.fst.fst
  | 1=>z.snd.fst
  | 2=>z.fst.snd
  | _=>z.snd.snd

/-- Exact original normalized projection of a graded coefficient. If its
actual evaluated/scaled value in the physical field is zero, the selected
residual jet vanishes. Does not assert the other components vanish. -/
theorem finiteScaleJet_sound (ι:D→+*K) (hi:Function.Injective ι)
    (ρ:D→+*E) (a:D) (ha:a≠0) (hρ:ρ a=0) (b:K) (hb:b≠0)
    (j:ℕ) (z:DualNumber D[X]) (hz:finiteScaleColor j z)
    (he:finiteDualScaleMap (eval₂RingHom ι (ι a)) b z=0):
    finiteScalePick j (finiteDualScaleMap (finiteScaleJet ρ) 1 z)=0:=by
  have hf:=congrArg TrivSqZeroExt.fst he
  change z.fst.eval₂ ι (ι a)=0 at hf
  rw [eval₂_at_apply] at hf
  have hfe:z.fst.eval a=0:=hi (hf.trans (map_zero ι).symm)
  have hs:=congrArg TrivSqZeroExt.snd he
  change b*z.snd.eval₂ ι (ι a)=0 at hs
  rw [eval₂_at_apply] at hs
  have hse:z.snd.eval a=0:=hi (((mul_eq_zero.mp hs).resolve_left hb).trans (map_zero ι).symm)
  have hc:j%4=0∨j%4=1∨j%4=2∨j%4=3:=by omega
  rcases hc with h|h|h|h
  · rw [finiteScalePick,h]
    change ρ (z.fst.coeff 0)=0
    exact secondFinite_scalePolynomial_leading_residue ρ a ha hρ z.fst 0 (by simp) hfe
  · have H:ρ (z.snd.coeff 0)=0:=
      secondFinite_scalePolynomial_leading_residue ρ a ha hρ z.snd 0 (by simp) hse
    rw [finiteScalePick,h]
    change (1*finiteScaleJet ρ z.snd).fst=0
    rw [one_mul]
    exact H
  · have hd:X∣z.fst:=by
      simp only [finiteScaleColor,h] at hz
      exact hz.2
    rw [finiteScalePick,h]
    change ρ (z.fst.coeff 1)=0
    exact secondFinite_scalePolynomial_leading_residue ρ a ha hρ z.fst 1 (by simpa only [pow_one] using hd) hfe
  · have hd:X∣z.snd:=by
      simp only [finiteScaleColor,h] at hz
      exact hz.2
    have H:ρ (z.snd.coeff 1)=0:=
      secondFinite_scalePolynomial_leading_residue ρ a ha hρ z.snd 1 (by simpa only [pow_one] using hd) hse
    rw [finiteScalePick,h]
    change (1*finiteScaleJet ρ z.snd).snd=0
    rw [one_mul]
    exact H

#print axioms finiteScaleJet_sound
end
end MultiplicationBudget.BReflection.Semilinear
