import TrigBuild

namespace Trig

variable {K : Type*} [Field K] [CharZero K]

/-- Both ends on the same cubic, plus the coefficient that separates
    the two radical contributions on the second side. -/
theorem hesse_coupling (A : Source K) (B : Raw K) (hy : A.δ^3=B.y)
    (hp : A.τ=(1-B.y)*B.t) :
    target A.chart.Z A.chart.ξ B.y ((1-B.y)*B.t) ∧
    target B.chart.Z B.chart.ξ B.y ((1-B.y)*B.t) ∧
    2*B.s*B.l/(B.s*(B.s^2-B.l^2))=1/(B.s-B.l)-1/(B.s+B.l) := by
  have ha : target A.chart.Z A.chart.ξ (A.δ^3) A.τ := A.chart.maps
  rw [hy,hp] at ha
  exact ⟨ha,B.chart.maps,B.chart.difference⟩

omit [CharZero K] in
/-- The two Legendre images, and the cross-multiplied normalizations
    of the relative differential dL/V in the two affine charts. -/
theorem legendre_coupling (S : Surface K) (P : Points K)
    (hr : S.R=P.R) (hx : S.x=P.x) :
    legendre S.v S.l S.lam ∧ legendre P.v P.l S.lam ∧
    2*S.U*(2*S.R/(1-S.R))*((1-S.R*S.w)*(1-S.w)*S.z)=(1-S.R)*S.v ∧
    P.h*(P.R*P.a-P.R*P.b)/(P.w-P.R*P.b)^2*P.Y=(1-S.R)*P.v := by
  have hl : S.lam=P.lam := by unfold Surface.lam Points.lam; rw [hr,hx]
  exact ⟨S.maps,hl.symm ▸ P.maps,S.tangent,hr.symm ▸ P.tangent⟩

end Trig
