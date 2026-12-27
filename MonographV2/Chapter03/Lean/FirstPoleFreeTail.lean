import FirstPoleFreeSeven
import FirstPoleFreeMore
import FirstPoleFreeRead
import FirstPoleFreePhase

/-! Eliminate the third and fifth odd entries of the first remainder together, then compute the exact residual corrections from the seventh and tenth projections. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 5700000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

namespace Linear
section
section
open Tangent
variable {E : Type} [Field E] [CharZero E]

def finalPair (v w l p : ℕ → E) : Prop :=
  p 3-w 2*p 5=2*interceptL w l*l 5/3+
    2*(v 4-w 0-2*w 2^2)*interceptL w l-interceptU w p

theorem jet_pair (u : SplitJet E) (b : u.d.coeff 2= -2) (k : u.V.coeff 3=2*u.W.coeff 1)
    (f : u.L.coeff 3=0) (d : u.D₀=0) :
    u.J.coeff 1-u.W.coeff 1*u.J.coeff 2=2*u.L₀*u.h.coeff 2/3+
      2*(u.V.coeff 2-u.W.coeff 0-2*u.W.coeff 1^2)*u.L₀-u.U₀ := by
  obtain ⟨e,g⟩ := u.vertical_low b k f d
  rw [e,g]
  unfold SplitJet.L₀ SplitJet.U₀
  ring

#print axioms jet_pair
end

section
variable [CharZero K] [Algebra PencilField K] {A : ValuationSubring K}

theorem original_pair (hc : CenteredAtZero A.valuation)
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
    firstK v w=0 → p 11=0 → v 5= -2 → l 6=0 → interceptD v w=0 →
    finalPair v w l p := by
  let : CharZero (ResidueField A) := residual_charZero hc
  intro a Y T V W L P v w l p z h k pe b f d
  have hy : Centered Y 32 := AffineB.F_top _
  have ok : SectionOK Y a T := sectionT_ok hy a
  have p9 : P.coeff 9=V.coeff 6*P.coeff 11 := by
    change (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11
    rw [ok.P9,ok.P11,mul_assoc]
  have gy := target_grade A.valuation (A.valuation ω) hc x large.le
  have sy := shadow_zero_of_small h.ne
    (target_grade A.valuation (A.valuation (parameter K)) hc x le_rfl) large
  obtain ⟨u,uv,uw,ul,up,ud,_,uh,uj,_⟩ :=
    h.split_section ok.cent ok.z0 ok.z4 ok.P10 p9 pe gy sy
  have e : u.V.coeff 3=2*u.W.coeff 1 := by
    rw [uv,uw,shadow_coeff,shadow_coeff]
    exact sub_eq_zero.mp k
  have j : u.L.coeff 3=0 := by rw [ul,shadow_coeff];exact f
  have g : u.d.coeff 2= -2 := by rw [ud,shadow_coeff];exact b
  have i : u.D₀=0 := by
    simp only [SplitJet.D₀,uv,uw,shadow_coeff]
    exact d
  have r := jet_pair u g e j i
  simp only [SplitJet.L₀,SplitJet.U₀,uv,uw,ul,up,uh,uj,shadow_coeff] at r
  exact r

#print axioms original_pair
end
end

section
section
variable {A : ValuationSubring K} {ω z : K}
variable {T V W L P O : K[X]} {t c s r : K}
variable (h : Window A ω T V W L P O t c s r z)
include h

theorem remainder_value [CharZero (ResidueField A)]
    (hp : P.natDegree≤11)
    (ex : red A (z*s)=0) (p : view A ω P 11=0)
    (hk : firstK (view A ω V) (view A ω W)=0)
    (db : view A ω V 5= -2) (dl : view A ω W 1=3)
    (dy : red A (z*r/ω)= -8/3)
    (dh : directionH (view A ω V) (view A ω W)=0)
    (q : finalPair (view A ω V) (view A ω W) (view A ω L) (view A ω P))
    (p7 : view A ω P 7=2*interceptL (view A ω W) (view A ω L)) :
    let w := view A ω W
    let u := view A ω P
    let l := view A ω L
    reads A (rem7 T V W P O z (z*s) (z*r)/ω)
      (-4*interceptU w u/3-2*l 5*interceptL w l/3) := by
  intro w u l
  obtain ⟨a,b,d⟩ := high_values h ex p hk db dy
  have m := seventh_value h hp ex p hk db dl dy dh
  have g := reads.odd (i:=5) h.ne h.good.v0 (by decide)
  have j := reads.even (i:=6) h.good.v0 (by decide)
  have v := reads.even (i:=4) h.good.v0 (by decide)
  have e := ((m.sub (g.mul b)).sub (j.mul d)).sub ((v.sub (j.mul j)).mul a)
  have v6 : view A ω V 6=2*view A ω W 2 := sub_eq_zero.mp hk
  rw [db,v6,p7] at e
  unfold rem7
  convert e using 1
  · ring
  unfold finalPair interceptU at q
  unfold w l u interceptU
  linear_combination q

#print axioms remainder_value
end

section
variable {A : ValuationSubring K} {ω z : K}
variable {T V W L P O : K[X]} {t c s r : K}
variable (h : Window A ω T V W L P O t c s r z)
include h

theorem error_values [CharZero (ResidueField A)]
    (hp : P.natDegree≤11)
    (ex : red A (z*s)=0) (p : view A ω P 11=0)
    (hk : firstK (view A ω V) (view A ω W)=0)
    (db : view A ω V 5= -2) (dl : view A ω W 1=3)
    (dy : red A (z*r/ω)= -8/3)
    (dh : directionH (view A ω V) (view A ω W)=0)
    (q : finalPair (view A ω V) (view A ω W) (view A ω L) (view A ω P))
    (p7 : view A ω P 7=2*interceptL (view A ω W) (view A ω L))
    (ak : reads A (t*kCol V W) (-(interceptL (view A ω W) (view A ω L))/8))
    (ss : reads A s (-3*interceptL (view A ω W) (view A ω L)/8))
    (cc : reads A (z*c) (-3*view A ω L 5/16)) :
    let w := view A ω W
    let u := view A ω P
    let l := view A ω L
    let a := interceptL w l
    let b := interceptU w u
    reads A (tenthError T V W P O z c s r) (9*l 5*a/64-b) ∧
      reads A (seventhError T V W L P O t z c s r ω) (l 5*a/3-4*b/3) := by
  intro w u l a b
  have e := (high_values h ex p hk db dy).2.1
  have f := remainder_value h hp ex p hk db dl dy dh q p7
  have z₀ := reads.of_lt h.tiny
  have g := reads.odd (i:=5) h.ne h.good.l (by decide)
  have k := reads.even (i:=2) h.good.w (by decide)
  have n := h.n_read
  rw [directionN,p,mul_zero,zero_sub,p7] at n
  have x := (e.add (cc.twice.mul ss)).sub ((k.mul z₀).mul (ss.mul ss))
  have y := (((ak.mul g).add (cc.mul n)).sub (ss.twice.mul g)).add f
  unfold a b w u l
  constructor
  · unfold tenthError interceptU
    convert x using 1 <;> ring
  unfold seventhError
  convert y using 1
  ring

#print axioms error_values
end
end

end Linear
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
