import FirstPoleFreeSeven
import FirstPoleFreeMore
import FirstPoleFreeRead
import FirstPoleHorizontalBasics

/-! Use the same odd lift for the two lower coefficients. The seventh remainder then has the residual value determined by the second and fourth coefficients of L. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 5900000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

namespace Horizontal

open Linear

open Tangent
section
variable [CharZero K] [Algebra PencilField K] {A : ValuationSubring K}

theorem secondary_low (hc : CenteredAtZero A.valuation)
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
    let l := view A ω L
    let p := view A ω P
    let z := a.t⁻¹
    Window A ω T V W L P (Y%ₘT) a.t a.c a.s a.r z →
    p 11=0 → v 5=0 → l 5=1 →
    p 5=2*l 4/3 ∧ p 3=2*l 2/3 := by
  let : CharZero (ResidueField A) := residual_charZero hc
  intro a Y T V W L P v l p z h pe b f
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
  have i : u.d.coeff 2=0 := by rw [ud,shadow_coeff];exact b
  have j : u.h.coeff 2=1 := by rw [uh,shadow_coeff];exact f
  have q := (u.horizontal_low i j).2
  simp only [uj,ul,shadow_coeff] at q
  exact q

#print axioms secondary_low
end

section
section
variable {A : ValuationSubring K} {ω z : K}
variable {T V W L P O : K[X]} {t c s r : K}
variable (h : Window A ω T V W L P O t c s r z)
include h

theorem seventh_value
    (hp : P.natDegree≤11)
    (ex : red A (z*s)=0) (p : view A ω P 11=0)
    (hk : firstK (view A ω V) (view A ω W)=0)
    (db : view A ω V 5=0) (dl : view A ω W 1=0)
    (dy : red A (z*r/ω)=0)
    (dh : directionH (view A ω V) (view A ω W)=0) :
    let w := view A ω W
    let u := view A ω P
    reads A (e7 T V W P O z (z*s) (z*r)/ω)
      (-(w 0*u 7+w 2*u 5+u 3)) := by
  intro w u
  have k := reads.even (i:=2) h.good.w (by decide)
  have l := reads.odd (i:=1) h.ne h.good.w (by decide)
  have a := reads.even (i:=6) h.good.v0 (by decide)
  have b := reads.odd (i:=5) h.ne h.good.v0 (by decide)
  have i := reads.odd (i:=3) h.ne h.good.v0 (by decide)
  have g := reads.even (i:=0) h.good.w (by decide)
  have d := reads.of_le h.reduced_shift
  have q := reads.of_le h.shift
  have p₁ := reads.odd (i:=11) h.ne h.good.p (by decide)
  have p₀ := reads.of_lt (((h.good.p 11).2 (by decide)).trans_lt h.small)
  have p8 := reads.even (i:=8) h.good.p (by decide)
  have p7 := reads.odd (i:=7) h.ne h.good.p (by decide)
  have p6 := reads.even (i:=6) h.good.p (by decide)
  have p5 := reads.odd (i:=5) h.ne h.good.p (by decide)
  have p3 := reads.odd (i:=3) h.ne h.good.p (by decide)
  have t4 := reads.even (i:=4) h.good.t (by decide)
  have t6 := reads.even (i:=6) h.good.t (by decide)
  have o7 := reads.odd (i:=7) h.ne h.good.o (by decide)
  have n0 := reads.of_lt h.tiny
  have zero : reads A (0:K) 0 := ⟨(map_zero _).le.trans zero_le,red_zero _⟩
  have j0 := (zero.sub (p8.sub ((reads.of_le (h.good.v0 5).1).mul p₀))).sub
    ((reads.of_le (h.linear.trans h.small.le)).mul p₀)
  obtain ⟨jt,ee⟩ := ordinary_terms h.div h.oct h.quart h.deg hp (z*s) (z*r)
  have h6 : view A ω V 6=2*view A ω W 2 := sub_eq_zero.mp hk
  have h3 : view A ω V 3=0 := by
    unfold directionH at dh
    rw [h6,db,dl] at dh
    linear_combination dh
  have jt7 : reads A (T.coeff 7/ω) 0 := by
    rw [jt]
    have ft := (i.add (k.mul b)).add (l.mul a)
    rw [db,dl,h3,h6] at ft
    convert ft using 1 <;> ring
  have left := (((g.mul p7).add (l.mul p6)).add (k.mul p5)).add p3
  have right := ((left.add ((q.mul p5).add (d.mul p6))).sub
    ((p₁.mul t4).add ((q.mul p₁).mul t6))).add (j0.mul jt7)
  have e := (n0.mul o7).sub right
  rw [ex,dy,dl,p] at e
  rw [e7,ee]
  unfold u w
  convert e using 1 <;> ring

#print axioms seventh_value
end
end

section
section
variable {A : ValuationSubring K} {ω z : K}
variable {T V W L P O : K[X]} {t c s r : K}
variable (h : Window A ω T V W L P O t c s r z)
include h

theorem high_values
    (ex : red A (z*s)=0) (p : view A ω P 11=0)
    (hk : firstK (view A ω V) (view A ω W)=0)
    (db : view A ω V 5=0)
    (dy : red A (z*r/ω)=0) :
    let w := view A ω W
    let u := view A ω P
    reads A (e11 V W P O z (z*s)/ω) (-u 7) ∧
    reads A (e10 T V W P O z (z*s) (z*r)) (2*w 2*u 8-u 6) ∧
    reads A (e9 T V W P O z (z*s) (z*r)/ω) (-u 5-w 2*u 7) := by
  intro w u
  have h6 : view A ω V 6=2*view A ω W 2 := sub_eq_zero.mp hk
  have k := reads.even (i:=2) h.good.w (by decide)
  have l := reads.of_le (h.good.w 1).1
  have a := reads.even (i:=6) h.good.v0 (by decide)
  have m := reads.even (i:=0) h.good.w (by decide)
  have b := reads.odd (i:=5) h.ne h.good.v0 (by decide)
  have b0 := reads.of_le (h.good.v0 5).1
  have j := reads.even (i:=4) h.good.v0 (by decide)
  have d := reads.of_le h.reduced_shift
  have d0 := reads.of_le (h.linear.trans h.small.le)
  have x := reads.of_le h.shift
  have p₁ := reads.odd (i:=11) h.ne h.good.p (by decide)
  have p₀ := reads.of_lt (((h.good.p 11).2 (by decide)).trans_lt h.small)
  have p8 := reads.even (i:=8) h.good.p (by decide)
  have p7 := reads.odd (i:=7) h.ne h.good.p (by decide)
  have p6 := reads.even (i:=6) h.good.p (by decide)
  have p5 := reads.odd (i:=5) h.ne h.good.p (by decide)
  have t6 := reads.of_le (h.good.t 6).1
  have t7 := reads.of_le (h.good.t 7).1
  have t8 := reads.of_le (h.good.t 8).1
  have t9 := reads.of_le (h.good.t 9).1
  have t10 := reads.of_le (h.good.t 10).1
  have o9 := reads.odd (i:=9) h.ne h.good.o (by decide)
  have o10 := reads.even (i:=10) h.good.o (by decide)
  have o11 := reads.odd (i:=11) h.ne h.good.o (by decide)
  have n0 := reads.of_lt h.tiny
  have e := ((n0.mul o11).sub (p7.sub (p₁.mul j))).add ((x.mul p₁).mul k)
  have f := (((n0.mul o10).sub (x.mul (p8.sub (t9.mul p₀)))).add ((d0.mul k).mul p₀)).add
    (((a.mul p8).sub p6).add (p₀.mul ((t7.sub (l.mul a)).sub (t10.mul b0))))
  have g := ((((n0.mul o9).sub (x.mul (p7.sub (p₁.mul t8)))).sub (d.mul p8)).add
    ((((b.mul p8).sub p5).sub (k.mul p7)).add
      (p₁.mul ((t6.sub (m.mul a)).sub (t9.mul b0))))).add ((d.mul p₀).mul t9)
  rw [p,ex] at e
  rw [ex,h6] at f
  rw [ex,p,dy,db] at g
  unfold w u
  refine ⟨?_,?_,?_⟩
  · unfold e11
    convert e using 1 <;> ring
  · unfold e10
    convert f using 1
    ring
  unfold e9
  dsimp only
  convert g using 1 <;> ring

#print axioms high_values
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
    (db : view A ω V 5=0) (dl : view A ω W 1=0)
    (dy : red A (z*r/ω)=0)
    (dh : directionH (view A ω V) (view A ω W)=0)
    (q : view A ω P 3-view A ω W 2*view A ω P 5=2*interceptL (view A ω W) (view A ω L)/3)
    (p7 : view A ω P 7=0) :
    let w := view A ω W
    let l := view A ω L
    reads A (rem7 T V W P O z (z*s) (z*r)/ω)
      (-2*interceptL w l/3) := by
  intro w l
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
  unfold w l
  linear_combination q

#print axioms remainder_value
end
end

end Horizontal
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
