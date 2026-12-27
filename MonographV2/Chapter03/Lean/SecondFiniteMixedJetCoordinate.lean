import SecondFiniteScaleJetSound
import SecondFiniteProjectedData
import SecondFiniteHighReciprocalGrade

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.BRowBridge
noncomputable section
variable {D K E:Type} [CommRing D] [Field K] [CommRing E]
set_option maxHeartbeats 900000

/-- Recover the actual normalized mixed scalar, not merely the special case
when its physical value is zero. At a genuine first-direction scale with
zero residue the quotient evaluates to the selected mixed coefficient. -/
theorem finiteScaleJet_mixed_coordinate (ι:D→+*K) (hi:Function.Injective ι)
    (ρ:D→+*E) (a:D) (ha:a≠0) (hρ:ρ a=0) (b:K) (hb:b≠0)
    (z:DualNumber D[X]) (hz:finiteScaleColor 3 z):
    ∃ v:D, ι v=(finiteDualScaleMap (eval₂RingHom ι (ι a)) b z).snd/(ι a*b) ∧
      ρ v=finiteScalePick 3 (finiteDualScaleMap (finiteScaleJet ρ) 1 z):=by
  have hd:X∣z.snd:=by
    simp only [finiteScaleColor,show 3%4=3 by decide] at hz
    exact hz.2
  obtain ⟨p,hp⟩:=hd
  refine ⟨p.eval a,?_,?_⟩
  · change ι (p.eval a)=b*z.snd.eval₂ ι (ι a)/(ι a*b)
    rw [hp,eval₂_mul,eval₂_X,eval₂_at_apply]
    have hia:ι a≠0:=fun h=>ha (hi (h.trans (map_zero ι).symm))
    field_simp [hia,hb]
  · change ρ (p.eval a)=(1*finiteScaleJet ρ z.snd).snd
    rw [one_mul]
    change ρ (p.eval a)=ρ (z.snd.coeff 1)
    rw [hp,coeff_X_mul]
    rw [←eval_map_apply, hρ, ←coeff_zero_eq_eval_zero, coeff_map]

#print axioms finiteScaleJet_mixed_coordinate
end
end MultiplicationBudget.BReflection.Semilinear
