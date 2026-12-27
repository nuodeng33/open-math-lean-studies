import FirstPoleWideFront
import FirstPoleActualTangent
import FirstPoleHiddenCoeffs

/-! The top odd coefficient with no vanishing hypothesis on the seventh or eleventh slots. Read it at the actual representative. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

open Tangent
variable {A : ValuationSubring K} {ω z t c s r : K} {Y T : K[X]}
variable (h : Window A ω T (vOf Y T) (wOf Y T) (lOf Y T) (pOf Y T) (Y%ₘT) t c s r z)
include h

theorem Window.odd_presentation (hT : Centered T 12)
    (gy : (parityGrade A.valuation (A.valuation ω)).Good Y) (hy : shadow A ω Y 1=0) :
    let f := shadow A ω
    let V := vOf Y T
    let W := wOf Y T
    let L := lOf Y T
    let P := pOf Y T
    ∃ u : Front (ResidueField A),
      u.V=f V 0 ∧ u.W=f W 0 ∧ u.L=f L 0 ∧ u.H=f T 1 ∧
      u.d=f V 1 ∧ u.k=f W 1 ∧ u.h=f L 1 ∧ u.J=f P 1 ∧
      u.T=f T 0 := by
  intro f V W L P
  let R := Y%ₘT
  have hl : L.natDegree≤6 := h.deg
  have hp : P.natDegree<12 := p_bound hT
  have hr : R.natDegree<12 := rem_bound hT.monic hT.degree (by decide)
  obtain ⟨mt,nt,dt⟩ := shadow_center (A:=A) (ω:=ω) (n:=6) hT (by decide)
  obtain ⟨mv,nv,dv⟩ := shadow_center (A:=A) (ω:=ω) (n:=4) h.oct (by decide)
  obtain ⟨mw,nw,dw⟩ := shadow_center (A:=A) (ω:=ω) (n:=2) h.quart (by decide)
  obtain ⟨t1,k1,_,odd⟩ := pair_relations h.ne h.small h.div (v_decompose Y T).symm
    ⟨h.good.t,gy,h.good.v0,h.good.w,h.good.l,h.good.p,h.good.o⟩
  rw [hy] at odd
  have p0 : (f P 0).natDegree≤5 := shadow_degree hp
  have p1 : (f P 1).natDegree≤5 := shadow_degree (by omega)
  have r1 : (f R 1).natDegree≤5 := shadow_degree (by omega)
  have high := front_cut mt nt dt p0 r1 odd
  let a : Front (ResidueField A) :=
    ⟨f T 0,f T 1,f V 0,f W 0,f L 0,f V 1,f W 1,f L 1,f P 1,mt,nt,mv,nv,mw,nw,
      shadow_degree (by omega),dt,dv,dw,shadow_degree (by omega),p1,t1,k1,high⟩
  exact ⟨a,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem Window.top_odd [CharZero (ResidueField A)] (hT : Centered T 12)
    (gy : (parityGrade A.valuation (A.valuation ω)).Good Y) (hy : shadow A ω Y 1=0) :
    let v := view A ω (vOf Y T)
    let w := view A ω (wOf Y T)
    let l := view A ω (lOf Y T)
    let p := view A ω (pOf Y T)
    p 11= -3*v 5*Front.intercept (v 6) (v 4) (v 2) (w 2) (w 0)-
      v 5*l 6+2*l 5*w 2-2*l 3 := by
  intro v w l p
  obtain ⟨u,uv,uw,ul,_,ud,_,uh,uj,_⟩ := h.odd_presentation hT gy hy
  have a := u.top_remainder
  simp only [uv,uw,ul,ud,uh,uj,shadow_coeff] at a
  exact a

#print axioms Window.odd_presentation
#print axioms Window.top_odd
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
