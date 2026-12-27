import FirstPoleFreeLower
import FirstPoleFreeVal

/-! Two exact divided differences for the low polynomial. Sampling at zero and at the two signs keeps the coefficient bounds even if a displacement vanishes. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 7900000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

namespace Horizontal

open Linear

def sample (T V W L P O : K[X]) (ω z x y : K) :=
  skew V W (Peak.Wide.lower T V W L P O z 1 x y)/ω

def diff (f : K → K) (a : K) :=
  (f 1-f (-1)+a*(f 1+f (-1)-2*f 0))/2

theorem quadratic_line [CharZero K] (T V W L P O : K[X]) (ω x y p q d : K) :
    let f := fun t : K => sample T V W L P O ω (t*p) (x+t*q) y
    f d=f 0+d*diff f d := by
  intro f
  let R := fun t : K => Peak.Wide.lower T V W L P O (t*p) 1 (x+t*q) y
  have eq : C 2*(R d-R 0)=C d*(R 1-R (-1)+C d*(R 1+R (-1)-C 2*R 0)) := by
    simp only [R,Peak.Wide.lower,Peak.Wide.quad,Peak.Wide.lin,Peak.Wide.B,
      Peak.Wide.Q,Peak.Wide.J,Peak.Wide.E,map_add,map_mul,map_pow,map_sub,
      map_neg,map_zero,map_one,map_ofNat]
    ring
  have co (i : ℕ) : 2*((R d).coeff i-(R 0).coeff i)=d*((R 1).coeff i-
      (R (-1)).coeff i+d*((R 1).coeff i+(R (-1)).coeff i-2*(R 0).coeff i)) := by
    have e := congrArg (fun b : K[X] => b.coeff i) eq
    simpa only [coeff_C_mul,coeff_add,coeff_sub] using e
  change skew V W (R d)/ω=skew V W (R 0)/ω+d*((skew V W (R 1)/ω-
    skew V W (R (-1))/ω+d*(skew V W (R 1)/ω+skew V W (R (-1))/ω-
      2*(skew V W (R 0)/ω)))/2)
  rw [skew_eq,skew_eq,skew_eq,skew_eq]
  unfold mixedRow
  linear_combination co 3/2/ω-W.coeff 2*co 5/2/ω-W.coeff 1*co 6/2/ω-
    (V.coeff 3-W.coeff 2*V.coeff 5-W.coeff 1*V.coeff 6)*co 8/2/ω

theorem diff_bound {A : ValuationSubring K} (b : A.valuation 2=1) {a : K}
    (ha : A.valuation a≤1) {f : K → K}
    (p : A.valuation (f 1)≤1) (n : A.valuation (f (-1))≤1) (z : A.valuation (f 0)≤1) :
    A.valuation (diff f a)≤1 := by
  unfold diff
  rw [map_div₀,b,div_one]
  exact A.valuation.map_add_le (A.valuation.map_sub_le p n)
    (Six.times_bounded A.valuation ha (A.valuation.map_sub_le (A.valuation.map_add_le p n)
      (reads.of_le z).twice.1))

#print axioms quadratic_line
#print axioms diff_bound

section
variable {A : ValuationSubring K} {ω z : K}
variable {T V W L P O : K[X]} {t c s r : K}
variable (h : Window A ω T V W L P O t c s r z)
include h

theorem skew_bound {F : K[X]} (hg : (parityGrade A.valuation (A.valuation ω)).Good F) :
    A.valuation (skew V W F/ω)≤1 := by
  have a := rescale_le h.ne (bounded_cut _ _ V F 6 h.good.v0 hg)
  have b := rescale_le h.ne (bounded_cut _ _ V F 5 h.good.v0 hg)
  have d := rescale_le h.ne (bounded_cut _ _ V F 3 h.good.v0 hg)
  rw [show (6:ℕ)%2=0 by decide,pow_zero,div_one] at a
  rw [show (5:ℕ)%2=1 by decide,pow_one] at b
  rw [show (3:ℕ)%2=1 by decide,pow_one] at d
  have e := ((reads.of_le d).sub ((reads.even (i:=2) h.good.w (by decide)).mul
    (reads.of_le b))).sub ((reads.odd (i:=1) h.ne h.good.w (by decide)).mul (reads.of_le a))
  unfold skew
  convert e.1 using 2
  ring

theorem sample_bound {m x y : K} (a : A.valuation m≤1) (b : A.valuation x≤1)
    (q : A.valuation y≤A.valuation ω) :
    A.valuation (sample T V W L P O ω m x y)≤1 :=
  skew_bound h (h.good.wide h.small.le a (map_one _).le b q).1

theorem sample_change [CharZero K] :
    ∃ a b : K, A.valuation a≤1 ∧ A.valuation b≤1 ∧
      sample T V W L P O ω z (z*s) (z*r)=sample T V W L P O ω 0 0 (z*r)+z*a+z*s*b := by
  let f := fun p : K => sample T V W L P O ω p (z*s) (z*r)
  let g := fun p : K => sample T V W L P O ω 0 p (z*r)
  have e₁ : f z=f 0+z*diff f z := by
    simpa only [f,mul_one,mul_zero,add_zero] using
      quadratic_line T V W L P O ω (z*s) (z*r) 1 0 z
  have e₂ : g (z*s)=g 0+z*s*diff g (z*s) := by
    simpa only [g,mul_one,mul_zero,zero_add] using
      quadratic_line T V W L P O ω 0 (z*r) 0 1 (z*s)
  have one : A.valuation 1≤1 := (map_one _).le
  have minus : A.valuation (-1)≤1 := by rw [A.valuation.map_neg];exact one
  have zero : A.valuation 0≤1 := (map_zero _).le.trans zero_le
  refine ⟨diff f z,diff g (z*s),diff_bound (f:=f) h.two h.tiny.le
    (sample_bound h one h.shift h.linear) (sample_bound h minus h.shift h.linear)
    (sample_bound h zero h.shift h.linear),diff_bound (f:=g) h.two h.shift
    (sample_bound h zero one h.linear) (sample_bound h zero minus h.linear)
    (sample_bound h zero zero h.linear),?_⟩
  change f z=g 0+z*diff f z+z*s*diff g (z*s)
  rw [e₁,show f 0=g (z*s) from rfl,e₂]
  ring

#print axioms skew_bound
#print axioms sample_change
end


section
variable {T V W L P O : K[X]}

def zeroBase (V W L P : K[X]) :=
  let k := W.coeff 2
  let l := W.coeff 1
  let M := W.coeff 0
  let F := L.coeff 6
  let G := L.coeff 5
  let J := adjustedJ W L
  G*k^3+(k^2-M)*(J-P.coeff 11)-k^2*l*F+l^2*G+
    (L.coeff 4+k*F)*adjustedH V W

theorem pure_axis (T P O : K[X]) (w : Centered W 4) (l : L.natDegree≤6) (y : K) :
    skew V W (Peak.Wide.lower T V W L P O 0 1 0 y)=
      zeroBase V W L P+2*y*(L.coeff 5*W.coeff 1+L.coeff 4*W.coeff 2-L.coeff 2)+
        y^2*a3 V W := by
  let p := P.coeff 11
  let m := P.coeff 8-V.coeff 5*p+y*p
  let F := Peak.Wide.lower T V W L P O 0 1 0 y
  have e : F=C (y^2)*(X^2*V)-W*L-C (2*y)*(X*L)+
      C p*(X^3*W)+C m*W+C (y*p)*X^4+C (y*m)*X := by
    unfold F m p
    simp only [Peak.Wide.lower,Peak.Wide.quad,Peak.Wide.B,Peak.Wide.E,Peak.Wide.Q,
      Peak.Wide.J,map_add,map_mul,map_pow,map_sub,map_neg,map_ofNat,map_one,map_zero]
    ring
  have w3 : W.coeff 3=0 := w.prev (by decide)
  have w5 : W.coeff 5=0 := coeff_eq_zero_above w.degree.le (by decide)
  have w6 : W.coeff 6=0 := coeff_eq_zero_above w.degree.le (by decide)
  have w8 : W.coeff 8=0 := coeff_eq_zero_above w.degree.le (by decide)
  have l7 : L.coeff 7=0 := coeff_eq_zero_above l (by decide)
  have r8 : F.coeff 8=y^2*V.coeff 6-(L.coeff 4+W.coeff 2*L.coeff 6) := by
    rw [e]
    simp only [coeff_add,coeff_sub,coeff_C_mul]
    rw [SecondPole.coeff_window w.degree.le l 8 (by decide)]
    norm_num [SecondPole.divWindow,coeff_X_pow_mul',coeff_X_mul,coeff_X_pow,coeff_X,
      w.top,w3,w5,w8,l7]
    ring
  have r6 : F.coeff 6=y^2*V.coeff 4-(L.coeff 2+W.coeff 2*L.coeff 4+
      W.coeff 1*L.coeff 5+W.coeff 0*L.coeff 6)-2*y*L.coeff 5 := by
    rw [e]
    simp only [coeff_add,coeff_sub,coeff_C_mul]
    rw [SecondPole.coeff_window w.degree.le l 6 (by decide)]
    norm_num [SecondPole.divWindow,coeff_X_pow_mul',coeff_X_mul,coeff_X_pow,coeff_X,
      w.top,w3,w6]
    ring
  have r5 : F.coeff 5=y^2*V.coeff 3-(L.coeff 1+W.coeff 2*L.coeff 3+
      W.coeff 1*L.coeff 4+W.coeff 0*L.coeff 5)-2*y*L.coeff 4+p*W.coeff 2 := by
    rw [e]
    simp only [coeff_add,coeff_sub,coeff_C_mul]
    rw [SecondPole.coeff_window w.degree.le l 5 (by decide)]
    norm_num [SecondPole.divWindow,coeff_X_pow_mul',coeff_X_mul,coeff_X_pow,coeff_X,
      w.top,w3,w5]
    ring
  have r3 : F.coeff 3=y^2*V.coeff 1-(W.coeff 2*L.coeff 1+W.coeff 1*L.coeff 2+
      W.coeff 0*L.coeff 3)-2*y*L.coeff 2+p*W.coeff 0 := by
    rw [e]
    simp only [coeff_add,coeff_sub,coeff_C_mul]
    rw [SecondPole.coeff_window w.degree.le l 3 (by decide)]
    norm_num [SecondPole.divWindow,coeff_X_pow_mul',coeff_X_mul,coeff_X_pow,coeff_X,w3]
    ring
  change skew V W F=_
  rw [skew_eq,mixedRow,r3,r5,r6,r8]
  unfold zeroBase adjustedJ adjustedH a3 a5 a6 mixedRow p
  ring

#print axioms pure_axis
end

end Horizontal
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
