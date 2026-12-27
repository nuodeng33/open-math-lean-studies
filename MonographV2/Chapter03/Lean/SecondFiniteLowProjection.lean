import SecondFiniteScaleJetSound
import SecondFiniteLowProgram
import SecondActualDualRows

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 1000000
variable {D K E:Type} [CommRing D] [IsDomain D] [Algebra ℚ D]
  [Field K] [Algebra ℚ K] [Field E] [Algebra ℚ E]
local instance (T:Type) [CommRing T] [Algebra ℚ T]:Algebra ℚ (DualNumber T):=secondDualRatAlgebra T

/-- Physical zero of the original low program implies exactly its selected
normalized two-direction residue equation. The coefficient program is
identical on both sides: actual evaluation and the residue jet commute
with the true monic divisions. No expanded row certificate is assumed. -/
theorem finiteLowProgram_projected_zero
    (ι:D→+*K) (hi:Function.Injective ι) (ρ:D→+*E)
    (a:D) (ha:a≠0) (hρ:ρ a=0) (b:K) (hb:b≠0)
    {Y:(DualNumber D[X])[X]} (hy:Centered Y 32)
    (hY:(finiteScaleGrade (D:=D)).Good Y) (w:RowInput (DualNumber D[X])) (e:DualNumber D[X])
    (hca:finiteScaleColor 10 w.a) (hcb:finiteScaleColor 9 w.b) (hcd:finiteScaleColor 8 w.d)
    (hcf:finiteScaleColor 6 w.f) (hcg:finiteScaleColor 5 w.g) (hce:finiteScaleColor 3 e)
    (hct:finiteScaleColor 0 w.t) (hcc:finiteScaleColor 0 w.c)
    (hcs:finiteScaleColor 2 w.s) (hcr:finiteScaleColor 1 w.r) (j:ℕ)
    (hz:let φ:=finiteDualScaleMap (eval₂RingHom ι (ι a)) b
      (finiteLowProgram (Y.map φ) (mapRowInput φ w) (φ e)).coeff j=0):
    let ψ:=finiteDualScaleMap (finiteScaleJet ρ) 1
    finiteScalePick j ((finiteLowProgram (Y.map ψ) (mapRowInput ψ w) (ψ e)).coeff j)=0:=by
  dsimp only at hz ⊢
  let φ:=finiteDualScaleMap (eval₂RingHom ι (ι a)) b
  let ψ:DualNumber D[X]→+*DualNumber (DualNumber E):=finiteDualScaleMap (finiteScaleJet ρ) 1
  let P:=finiteLowProgram Y w e
  let g:=finiteScaleGrade (D:=D)
  have hrat (r:ℚ):g.pure 0 (algebraMap ℚ (DualNumber D[X]) r):=by
    change (0:D[X])=0 ∧ True
    exact ⟨rfl,trivial⟩
  have hgood:g.Good P:=finiteLowProgram_good g hrat hy hY w e hca hcb hcd hcf hcg hce hct hcc hcs hcr
  have hφ:φ (P.coeff j)=0:=by
    change φ ((finiteLowProgram Y w e).coeff j)=0
    rw [←coeff_map,finiteLowProgram_map φ hy]
    exact hz
  have hψ:finiteScalePick j (ψ (P.coeff j))=0:=
    finiteScaleJet_sound ι hi ρ a ha hρ b hb j (P.coeff j) (hgood j) hφ
  have heq:ψ (P.coeff j)=(finiteLowProgram (Y.map ψ) (mapRowInput ψ w) (ψ e)).coeff j:=by
    change ψ ((finiteLowProgram Y w e).coeff j)=_
    rw [←coeff_map]
    have H:=@finiteLowProgram_map (DualNumber D[X]) (DualNumber (DualNumber E))
      (inferInstanceAs (CommRing (DualNumber D[X])))
      (inferInstanceAs (Nontrivial (DualNumber D[X])))
      (secondDualRatAlgebra D[X])
      (inferInstanceAs (CommRing (DualNumber (DualNumber E))))
      (secondDualRatAlgebra (DualNumber E)) ψ Y hy w e
    exact congrArg (fun p:(DualNumber (DualNumber E))[X]=>p.coeff j) H
  rw [←heq]
  exact hψ

#print axioms finiteLowProgram_projected_zero
end
end MultiplicationBudget.BReflection.Semilinear
