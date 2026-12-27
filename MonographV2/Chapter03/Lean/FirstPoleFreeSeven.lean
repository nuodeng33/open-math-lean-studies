import FirstPoleWideMixedB
import FirstPoleWideFront
import FirstPoleWideCounts
import FirstPoleWideThin

/-! Reduce all four errors in the upper equations. The seventh entry retains both displacements before reduction. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 6300000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

namespace Linear
section
section
variable {T V W L P : K[X]}

theorem ordinary_terms (eq : T=L+V*W) (hv : Centered V 8) (hw : Centered W 4)
    (hl : L.natDegree≤6) (hp : P.natDegree≤11) (x y : K) :
    T.coeff 7=V.coeff 3+W.coeff 2*V.coeff 5+W.coeff 1*V.coeff 6 ∧
    (Peak.Wide.lin T V W P 1 x y).coeff 7=
      W.coeff 0*P.coeff 7+W.coeff 1*P.coeff 6+W.coeff 2*P.coeff 5+P.coeff 3+
      (x*P.coeff 5+y*P.coeff 6)-
      (P.coeff 11*T.coeff 4+x*P.coeff 11*T.coeff 6)+
      (-(P.coeff 8-V.coeff 5*P.coeff 11)-y*P.coeff 11)*T.coeff 7 := by
  have v7 : V.coeff 7=0 := hv.prev (by decide)
  have w3 : W.coeff 3=0 := hw.prev (by decide)
  have l7 : L.coeff 7=0 := coeff_eq_zero_above hl (by decide)
  constructor
  · rw [eq,coeff_add,l7,zero_add,mul_comm V W,
      SecondPole.coeff_window hw.degree.le hv.degree.le 7 (by decide)]
    norm_num [SecondPole.divWindow,hw.top,w3,v7]
    ring
  have wp : (W*P).coeff 7=W.coeff 0*P.coeff 7+W.coeff 1*P.coeff 6+
      W.coeff 2*P.coeff 5+P.coeff 3 := by
    rw [SecondPole.coeff_window hw.degree.le hp 7 (by decide)]
    norm_num [SecondPole.divWindow,hw.top,w3]
  have bp : (Peak.Wide.B x y*P).coeff 7=x*P.coeff 5+y*P.coeff 6 := by
    rw [Peak.Wide.B,add_mul,mul_assoc,mul_assoc (C y),coeff_add,coeff_C_mul,
      coeff_C_mul,coeff_X_pow_mul',ite_eq_left (by decide)]
    change x*P.coeff 5+y*(X*P).coeff (6+1)=_
    rw [coeff_X_mul]
  rw [Peak.Wide.lin,Peak.Wide.E,map_one,one_mul,add_mul,coeff_add,coeff_add,wp,bp,
    mul_comm T (Peak.Wide.J V P 1 x y)]
  have applyJ (a b d : K) :
      ((C a*X^3+C b*X+C d)*T).coeff 7=a*T.coeff 4+b*T.coeff 6+d*T.coeff 7 := by
    rw [add_mul,add_mul,mul_assoc,mul_assoc (C b),coeff_add,coeff_add,coeff_C_mul,
      coeff_C_mul,coeff_C_mul,coeff_X_pow_mul',ite_eq_left (by decide)]
    change a*T.coeff 4+b*(X*T).coeff (6+1)+d*T.coeff 7=_
    rw [coeff_X_mul]
  unfold Peak.Wide.J
  dsimp only
  rw [applyJ]
  ring

#print axioms ordinary_terms
end
end

section
section
variable {A : ValuationSubring K} {ω z : K}
variable {T V W L P O : K[X]} {t c s r : K}
variable (h : Window A ω T V W L P O t c s r z)
include h

theorem seventh_value [CharZero (ResidueField A)]
    (hp : P.natDegree≤11)
    (ex : red A (z*s)=0) (p : view A ω P 11=0)
    (hk : firstK (view A ω V) (view A ω W)=0)
    (db : view A ω V 5= -2) (dl : view A ω W 1=3)
    (dy : red A (z*r/ω)= -8/3)
    (dh : directionH (view A ω V) (view A ω W)=0) :
    let w := view A ω W
    let u := view A ω P
    reads A (e7 T V W P O z (z*s) (z*r)/ω)
      (-(w 0*u 7+u 6/3+w 2*u 5+u 3-2*w 2*u 8)) := by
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
  have h3 : view A ω V 3= -2*view A ω W 2 := by
    unfold directionH at dh
    rw [h6,db,dl] at dh
    linear_combination dh
  have jt7 : reads A (T.coeff 7/ω) (2*w 2) := by
    rw [jt]
    unfold w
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
  unfold w at e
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

theorem high_values [CharZero (ResidueField A)]
    (ex : red A (z*s)=0) (p : view A ω P 11=0)
    (hk : firstK (view A ω V) (view A ω W)=0)
    (db : view A ω V 5= -2)
    (dy : red A (z*r/ω)= -8/3) :
    let w := view A ω W
    let u := view A ω P
    reads A (e11 V W P O z (z*s)/ω) (-u 7) ∧
    reads A (e10 T V W P O z (z*s) (z*r)) (2*w 2*u 8-u 6) ∧
    reads A (e9 T V W P O z (z*s) (z*r)/ω) (2*u 8/3-u 5-w 2*u 7) := by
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

end Linear
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
