import FirstPeakOcticJetDepthFace

/-! The leading coordinates in the first four low equations. All coefficients use the selected actual shifted section. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

namespace Depth
open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual Rates
open Residual.Paired QuarticPole
open InverseX (h0 h1 η)

open Tenth.Rescaled
variable {K : Type} [Field K] [CharZero K] {y : K[X]} {w : RowInput K} {a b : K}

namespace Slots
variable (g : Slots y w a b)
include g
theorem zero_level :
    let d := seed y w
    level d 0 11=0 ∧ level d 0 10= -w.f ∧ level d 0 9= -w.g ∧
      level d 0 7= -(lOf y (sectionT y w)).coeff 3-(secW y w).coeff 2*w.g-
          (secW y w).coeff 1*w.f+entry y w := by
  let d := seed y w
  have hv : Centered d.V 8 := g.oct
  have hw : Centered d.W 4 := g.fourth
  have hl : d.L.natDegree≤6 := g.low
  have r : d.r=0 := rfl
  have s : d.s=0 := rfl
  have e : (pOf d.Y d.T).coeff 11=d.P := rfl
  have m (i : ℕ) (hi : i≤10) := Six.coeff_window hw.degree.le hl i hi
  have l6 : d.L.coeff 6=w.f := g.ok.L6
  have l5 : d.L.coeff 5=w.g := g.ok.L5
  have z := eleven d hv hw g.ok.cent hl e
  rw [s,mul_zero,zero_mul] at z
  refine ⟨z,?_,?_,?_⟩
  · change level d 0 10=_
    rw [expanded d hv hw e 10 (by decide)]
    norm_num [exactSlot,m 10 (by decide),r,s,Six.divWindow,hw.top,l6]
  · change level d 0 9=_
    rw [expanded d hv hw e 9 (by decide)]
    norm_num [exactSlot,m 9 (by decide),r,s,Six.divWindow,hw.top,hw.prev (by decide),l5]
  change level d 0 7= -d.L.coeff 3-d.W.coeff 2*w.g-d.W.coeff 1*w.f+d.P
  rw [expanded d hv hw e 7 (by decide)]
  norm_num [exactSlot,m 7 (by decide),r,s,Six.divWindow,hw.top,hw.prev (by decide),l5,l6]
  ring

theorem base_zero :
    base y w a b 0 0=0 ∧ base y w a b 0 1= -w.f/a ∧
    base y w a b 0 2= -w.g/b ∧
    base y w a b 0 3=(-h1 y w-6*mix w a b+η y w/2)/(a*b) := by
  let d := seed y w
  have q (i : ℕ) :
      QuarticPole.quad d.T d.V d.W d.L (pOf d.Y d.T) (d.Y%ₘd.T) w.s w.r 1 0 1 0 i=level d 0 i := by
    simp only [QuarticPole.quad,one_mul,zero_mul,add_zero]
    rfl
  obtain ⟨z,f,o,k⟩ := g.zero_level
  have u (i : Fin 7) :
      base y w a b 0 i=actual y w 1 0 1 0 i/Paired.factor a b (bottom i) := rfl
  have m : actual y w 1 0 1 0 0=0 := (q 11).trans z
  have f0 : actual y w 1 0 1 0 1= -w.f := (q 10).trans f
  have g0 : actual y w 1 0 1 0 2= -w.g := (q 9).trans o
  have j : actual y w 1 0 1 0 3= -h1 y w-6*mix w a b+η y w/2 := by
    let p := QuarticPole.quad d.T d.V d.W d.L (pOf d.Y d.T) (d.Y%ₘd.T) w.s w.r 1 0 1 0
    change p 7-algebraMap ℚ K (1/4)*(y.coeff 29*p 10+y.coeff 30*p 9)=_
    unfold p
    rw [q,q,q,k,f,o,g.t1,g.t2]
    have l := g.l3
    unfold core at l
    norm_num
    unfold mix at l ⊢
    linear_combination -l
  rw [u,u,u,u,m,f0,g0,j,zero_div]
  exact ⟨rfl,rfl,rfl,rfl⟩

#print axioms zero_level
#print axioms base_zero
end Slots
end Depth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet

/-! The derivative of the eleventh remainder slot is the negative of the constant high coefficient. Its quadratic remainder is recovered from a single unit evaluation. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

namespace Depth
open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual Rates
open Residual.Paired QuarticPole
open InverseX (h0 h1 η)

variable {K : Type} [Field K] [CharZero K] {y : K[X]} {w : RowInput K} {a b : K}

namespace Slots
variable (g : Slots y w a b)
include g

theorem lin_eleven (s r : K) :
    let T := sectionT y w
    let V := secV y w
    let W := secW y w
    let P := pOf y T
    (Wide.lin T V W P 1 s r).coeff 11=h0 y w-s*W.coeff 2*entry y w := by
  let T := sectionT y w
  let V := secV y w
  let W := secW y w
  let P := pOf y T
  have hv : Centered V 8 := g.oct
  have hw : Centered W 4 := g.fourth
  have hT : Centered T 12 := g.ok.cent
  have t11 : T.coeff 11=0 := hT.prev (by decide)
  have p10 : P.coeff 10=0 := g.ok.P10
  have p9 : P.coeff 9=V.coeff 6*entry y w := by
    change P.coeff 9=V.coeff 6*P.coeff 11
    rw [show P.coeff 11=_ from g.ok.P11,show P.coeff 9=_ from g.ok.P9,mul_assoc];rfl
  have p7 : P.coeff 7=h0 y w+entry y w*V.coeff 4 := g.p7
  have p11 : P.coeff 11=entry y w := rfl
  have vv : V.coeff 7=0 := hv.prev (by decide)
  have ww : W.coeff 3=0 := hw.prev (by decide)
  have pl : P.natDegree≤11 := Nat.le_of_lt_succ (p_bound hT)
  have f : T.coeff 8=V.coeff 4+V.coeff 6*W.coeff 2+W.coeff 0 := by
    have e : T=lOf y T+V*W := (modByMonic_add_div _ _).symm
    have l0 : (lOf y T).coeff 8=0 := coeff_eq_zero_above g.low (by decide)
    have k := congrArg (fun t : K[X] => t.coeff 8) e
    change T.coeff 8=(lOf y T+V*W).coeff 8 at k
    rw [k,coeff_add,l0,Six.coeff_window hv.degree.le hw.degree.le 8 (by decide)]
    norm_num [Six.divWindow,hv.top,hw.top,vv,ww]
  have t10 : T.coeff 10=V.coeff 6+W.coeff 2 :=
    (Tenth.Rescaled.earlier (seed y w) g.oct g.fourth g.low).2.2
  have lin : Wide.lin T V W P 1 s r=W*P+C s*(X^2*P)+C r*(X^1*P)+
      C (-P.coeff 11)*(X^3*T)+C (-(s*P.coeff 11))*(X^1*T)+
      C (-(P.coeff 8-V.coeff 5*P.coeff 11)-r*P.coeff 11)*T := by
    simp only [Wide.lin,Wide.E,Wide.B,Wide.J,one_mul,map_one]
    ring
  change (Wide.lin T V W P 1 s r).coeff 11=h0 y w-s*W.coeff 2*entry y w
  rw [lin]
  simp only [coeff_add,coeff_C_mul,coeff_X_pow_mul']
  norm_num [Six.coeff_window hw.degree.le pl 11
    (by decide),Six.divWindow,t11,t10,f,p7,p9,p10,p11,hw.top,ww]
  ring

theorem first_base (z : K) :
    base y w a b z 0=z^2*(base y w a b 1 0+h0 y w/(a*b))-z*(h0 y w/(a*b)) := by
  let T := sectionT y w
  let V := secV y w
  let W := secW y w
  let L := lOf y T
  let P := pOf y T
  let O := y%ₘT
  have zero : V.coeff 11=0 := coeff_eq_zero_above g.oct.degree.le (by decide)
  have val (h : K) : (Wide.quad T V W L P 1 (h*w.s) (h*w.r)).coeff 11=
      2*(h*w.s)*(h*w.r) := by
    let d := Source.input y T (stub w 0 0 (h*w.s) (h*w.r)) (entry y w)
    have eq : Tenth.Rescaled.level d 0 11=2*(h*w.s)*(h*w.r) :=
      Tenth.Rescaled.eleven d g.oct g.fourth g.ok.cent g.low rfl
    change project V 11 (Wide.lower T V W L P O 0 1 (h*w.s) (h*w.r))=_ at eq
    simpa only [project,Wide.lower,map_zero,zero_pow (by decide : 2≠0),
      zero_mul,sub_zero,add_zero,zero,mul_zero] using eq
  let k := 2*w.s*w.r+w.s*W.coeff 2*entry y w+O.coeff 11
  have formula (h : K) : base y w a b h 0=(h^2*k-h*h0 y w)/(a*b) := by
    change (1*project V 11 (Wide.lower T V W L P O (1*h) 1 (h*w.s) (h*w.r))+0*_) /
      (a*b)=_
    rw [zero_mul,add_zero,one_mul,one_mul,project,zero,mul_zero,sub_zero,
      Wide.lower,coeff_add,coeff_sub,val,coeff_C_mul,coeff_C_mul]
    have l : (Wide.lin T V W P 1 (h*w.s) (h*w.r)).coeff 11=
        h0 y w-h*w.s*W.coeff 2*entry y w := g.lin_eleven _ _
    rw [l]
    unfold k
    ring
  rw [formula,formula]
  ring

#print axioms lin_eleven
#print axioms first_base
end Slots
end Depth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
