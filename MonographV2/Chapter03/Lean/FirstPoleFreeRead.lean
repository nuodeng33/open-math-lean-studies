import FirstPoleFreeGaps
import FirstPoleActualTangent
import FirstPoleWideFront

/-! A free seventh entry in the odd layer. The two monic divisions determine the top free slot and impose a restriction on the even entries. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 5100000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

section

open Tangent
variable {A : ValuationSubring K} {ω z t c s r : K} {Y T : K[X]}
variable (h : Window A ω T (vOf Y T) (wOf Y T) (lOf Y T) (pOf Y T) (Y%ₘT) t c s r z)
include h

theorem Window.split_section (hT : Centered T 12)
    (t0 : T.coeff 0=0) (t4 : T.coeff 4=0)
    (p10 : (pOf Y T).coeff 10=0) (p9 : (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11)
    (p11 : view A ω (pOf Y T) 11=0)
    (gy : (parityGrade A.valuation (A.valuation ω)).Good Y) (hy : shadow A ω Y 1=0) :
    let f := shadow A ω
    let V := vOf Y T
    let W := wOf Y T
    let L := lOf Y T
    let P := pOf Y T
    ∃ u : SplitJet (ResidueField A),
      u.V=f V 0 ∧ u.W=f W 0 ∧ u.L=f L 0 ∧ u.P=f P 0 ∧
      u.d=f V 1 ∧ u.k=f W 1 ∧ u.h=f L 1 ∧ u.J=f P 1 ∧
      f Y 0=u.R+u.T*u.P+u.T*u.T*u.V := by
  intro f V W L P
  let R := Y%ₘT
  have hl : L.natDegree≤6 := h.deg
  have hp : P.natDegree<12 := p_bound hT
  have hr : R.natDegree<12 := rem_bound hT.monic hT.degree (by decide)
  obtain ⟨mt,nt,dt⟩ := shadow_center (A:=A) (ω:=ω) (n:=6) hT (by decide)
  obtain ⟨mv,nv,dv⟩ := shadow_center (A:=A) (ω:=ω) (n:=4) h.oct (by decide)
  obtain ⟨mw,nw,dw⟩ := shadow_center (A:=A) (ω:=ω) (n:=2) h.quart (by decide)
  obtain ⟨t1,k1,even,odd⟩ := pair_relations h.ne h.small h.div (v_decompose Y T).symm
    ⟨h.good.t,gy,h.good.v0,h.good.w,h.good.l,h.good.p,h.good.o⟩
  rw [hy] at odd
  have p0 : (f P 0).natDegree≤5 := shadow_degree hp
  have p1 : (f P 1).natDegree≤5 := shadow_degree (by omega)
  have r1 : (f R 1).natDegree≤5 := shadow_degree (by omega)
  have v9 : view A ω P 9=0 := by
    have q := (reads.even (i:=6) h.good.v0 (by decide)).mul
      (reads.odd (i:=11) h.ne h.good.p (by decide))
    rw [p11,mul_zero] at q
    rw [view,layer_odd _ _ (by decide),show P.coeff 9=V.coeff 6*P.coeff 11 from p9,
      mul_div_assoc]
    exact q.2
  have p04 : (f P 0).natDegree≤4 := by
    refine degree_drop_of_coeff p0 ?_ (by decide)
    change (shadow A ω P 0).coeff 5=0
    rw [shadow_coeff]
    change view A ω P 10=0
    rw [view,show P.coeff 10=0 from p10,layer_zero]
  have p14 : (f P 1).natDegree≤4 :=
    degree_drop_of_coeff p1 ((shadow_coeff P 1 5).trans p11) (by decide)
  have p13 : (f P 1).natDegree≤3 :=
    degree_drop_of_coeff p14 ((shadow_coeff P 1 4).trans v9) (by decide)
  have u0 : (f T 0).coeff 0=0 := by
    rw [show f=shadow A ω from rfl,shadow_coeff,view,show (2:ℕ)*0+0=0 by rfl,t0,layer_zero]
  have u2 : (f T 0).coeff 2=0 := by
    rw [show f=shadow A ω from rfl,shadow_coeff,view,show (2:ℕ)*2+0=4 by rfl,t4,layer_zero]
  have high := front_cut mt nt dt p0 r1 odd
  let a : Front (ResidueField A) :=
    ⟨f T 0,f T 1,f V 0,f W 0,f L 0,f V 1,f W 1,f L 1,f P 1,mt,nt,mv,nv,mw,nw,
      shadow_degree (by omega),dt,dv,dw,shadow_degree (by omega),p1,t1,k1,high⟩
  let u : SplitJet (ResidueField A) :=
    ⟨a,f P 0,f R 0,f R 1,u0,u2,shadow_degree hr,r1,p04,p13,odd⟩
  exact ⟨u,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,even⟩

#print axioms Window.split_section
end

section
variable [CharZero K] [Algebra PencilField K] {A : ValuationSubring K}


def interceptD {E : Type} [Field E] (v w : ℕ → E) := v 2-v 4*w 2+w 2^3
def interceptL {E : Type} [Field E] (w l : ℕ → E) := l 2-l 4*w 2
def interceptU {E : Type} [Field E] (w p : ℕ → E) := p 6-2*w 2*p 8
def separated {E : Type} [Field E] (v w l p : ℕ → E) : Prop :=
  let d := interceptD v w
  let a := interceptL w l
  let u := interceptU w p
  ¬((d=0 ∧ a=0) ∨ (d=0 ∧ u=0) ∨ (a=0 ∧ u=0))

theorem original_split (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁))
    {ω : K}
    (large : A.valuation (parameter K)<A.valuation ω) :
    let a := origInput x.val
    let Y := AffineB.F x.val
    let T := sectionT Y a
    let V := vOf Y T
    let W := wOf Y T
    let L := lOf Y T
    let P := pOf Y T
    let v := view A ω V
    let w := view A ω W
    let l := view A ω L
    let p := view A ω P
    let z := a.t⁻¹
    Window A ω T V W L P (Y%ₘT) a.t a.c a.s a.r z →
    firstK v w=0 → directionJ w l=0 → p 11=0 →
    (p 7= -v 5*interceptL w l+l 6*(v 5*(w 0-w 2^2)+2*l 5/3)) ∧
    (l 6=0 → separated v w l p ∧ (v 5≠0 →
        interceptD v w=0 ∧ interceptL w l≠0 ∧ interceptU w p≠0)) := by
  let : CharZero (ResidueField A) := residual_charZero hc
  intro a Y T V W L P v w l p z h eq ej ep
  have hy : Centered Y 32 := AffineB.F_top _
  have ok : SectionOK Y a T := sectionT_ok hy a
  have p9 : P.coeff 9=V.coeff 6*P.coeff 11 := by
    change (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11
    rw [ok.P9,ok.P11,mul_assoc]
  have gy := target_grade A.valuation (A.valuation ω) hc x large.le
  have sy := shadow_zero_of_small h.ne
    (target_grade A.valuation (A.valuation (parameter K)) hc x le_rfl) large
  obtain ⟨u,uv,uw,ul,up,ud,uk,uh,uj,even⟩ :=
    h.split_section ok.cent ok.z0 ok.z4 ok.P10 p9 ep gy sy
  constructor
  · have slot := u.row_seven
    simp only [uj,ud,ul,uw,uh,shadow_coeff] at slot
    change p 7=v 5*(l 4*w 2-l 2)+l 6*(v 5*(w 0-w 2^2)+2*l 5/3) at slot
    unfold interceptL
    linear_combination slot
  intro f
  have k : u.V.coeff 3=2*u.W.coeff 1 := by
    rw [uv,uw,shadow_coeff,shadow_coeff]
    exact sub_eq_zero.mp eq
  have s : u.L.coeff 3=0 := by rw [ul,shadow_coeff];exact f
  have stable : ¬u.collapse := by
    intro bad
    obtain ⟨y,hy⟩ := u.triangular_count k s bad
    apply even_few hc x ω y (by decide)
    rw [even]
    exact hy
  constructor
  · simp only [SplitJet.collapse,SplitJet.D₀,SplitJet.L₀,SplitJet.U₀,
      uv,uw,ul,up,shadow_coeff] at stable
    exact stable
  intro nz
  have b : u.d.coeff 2≠0 := by rw [ud,shadow_coeff];exact nz
  have j : u.h.coeff 1=u.W.coeff 1*u.h.coeff 2 := by
    simp only [uh,uw,shadow_coeff]
    unfold directionJ at ej
    rw [f,mul_zero,sub_zero,sub_eq_zero] at ej
    exact ej
  have r := u.nonzero_pair k b s j stable
  simp only [SplitJet.D₀,SplitJet.L₀,SplitJet.U₀,uv,uw,ul,up,shadow_coeff] at r
  exact r

#print axioms original_split
end

end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
