import FirstPoleHorizontalFrameMap
import FirstPoleFreeLinear

/-! All input identities for the reduced horizontal system from the original fiber, including the parity grading and the odd lift. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 6300000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

namespace Horizontal

open Linear

namespace FiberRows
section
variable [CharZero K] [Algebra PencilField K] {A : ValuationSubring K}

theorem actual_inputs (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) {ω : K}
    (large : A.valuation (parameter K)<A.valuation ω)
    (rest : Remaining A x ω) (p : secondaryDirection A x ω) :
    (actualRows x.val ω).Inputs A := by
  let : CharZero (ResidueField A) := residual_charZero hc
  let w := origInput x.val
  let Y := AffineB.F x.val
  let T := sectionT Y w
  let V := vOf Y T
  let W := wOf Y T
  let L := lOf Y T
  let P := pOf Y T
  let O := Y%ₘT
  let a := actualRows x.val ω
  obtain ⟨win,hq,_,hk,ex,dh,_,_,dj,p₀,_⟩ := rest
  change Window A ω T V W L P O w.t w.c w.s w.r w.t⁻¹ at win
  obtain ⟨sc,dl,db,g,dy,p₇,sep⟩ := p
  have hy : Centered Y 32 := AffineB.F_top _
  have ok : SectionOK Y w T := sectionT_ok hy w
  have g₀ : L.coeff 5=ω := ok.L5.trans sc.symm
  have hp : P.natDegree≤11 := Nat.le_of_lt_succ (p_bound ok.cent)
  have gy := target_grade A.valuation (A.valuation ω) hc x large.le
  have a₀ := actual_main (A:=A) x.val ω win g₀ ex
  have sy := shadow_zero_of_small win.ne
    (target_grade A.valuation (A.valuation (parameter K)) hc x le_rfl) large
  have e : view A ω Y 25=0 := by
    have e₀ : (shadow A ω Y 1).coeff 12=0 := (congrArg (fun U : (ResidueField A)[X] => U.coeff 12) sy).trans (coeff_zero 12)
    rw [shadow_coeff] at e₀
    exact e₀
  obtain ⟨y,ej,en⟩ := original_high hc x ω win g₀
  have t := original_low win y e gy db dl dh g₀
  have p9 : P.coeff 9=V.coeff 6*P.coeff 11 := by
    change (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11
    rw [ok.P9,ok.P11,mul_assoc]
  have d : a.D=P-freeQuot V P*V :=
    reciprocal_const win.oct hp (modByMonic_add_div _ _) ok.P10 p9
  obtain ⟨gD,gM,gN,_,_⟩ := graded_four (parityGrade A.valuation (A.valuation ω))
    hy ok.cent gy win.good.t win.good.v0 win.good.w
  have yy := actual_targets hc x ω 29 (by decide)
  have eq : Y.coeff 29=3*V.coeff 5+2*W.coeff 1 := (top_three hy ok.cent).2.2.2.2.2
  change UpperError A ω V W (Y.coeff 29/ω) at yy
  rw [eq] at yy
  have hh := secondary_low hc x large win p₀ db g
  have low : view A ω P 3-view A ω W 2*view A ω P 5=2*interceptL (view A ω W) (view A ω L)/3 := by
    change view A ω P 5=2*view A ω L 4/3 ∧ view A ω P 3=2*view A ω L 2/3 at hh
    unfold interceptL
    rw [hh.1,hh.2]
    ring
  refine ⟨a₀,hq,dy,hk,db,dl,dh,dj,p₀,p₇,t,low,sep,hp,d,gD,gM,gN,yy,?_,?_⟩
  · change UpperError A ω V W (P.coeff 11/ω+2*(adjustedJ W L/ω)-
      lambdaCol V W/ω*(3*mainD V W/4+L.coeff 6/2+5*ω^2*(lambdaCol V W/ω)^2/256))
    rw [show 5*ω^2*(lambdaCol V W/ω)^2=5*(lambdaCol V W)^2 by field_simp [win.ne]]
    exact ej
  change UpperError A ω V W (adjustedN V P/ω+2*L.coeff 6/3-
    lambdaCol V W/ω*((L.coeff 2-W.coeff 2*L.coeff 4+
      (W.coeff 2^2-W.coeff 0)*L.coeff 6)/4+
      ω^2*(lambdaCol V W/ω)*(5*(lambdaCol V W/ω)*
        (-V.coeff 4+2*W.coeff 0+W.coeff 2^2)/256+3/32)))
  convert en using 1
  field_simp [win.ne]
  ring

#print axioms actual_inputs
end
end FiberRows
end Horizontal
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
