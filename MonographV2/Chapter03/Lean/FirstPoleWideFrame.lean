import FirstPoleWideOriginal
import FirstPoleWideRatio
import FirstPoleError

/-! Normalize the actual four projected identities at the quartic parameter and separate the scalar behavior at a unit and at a pole. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

section

structure Window (A : ValuationSubring K) (ω : K) (T V W L P O : K[X]) (t c s r z : K) : Prop where
  ne : ω≠0
  small : A.valuation ω<1
  inv : z*t=1
  tiny : A.valuation z<1
  two : A.valuation 2=1
  shift : A.valuation (z*s)≤1
  linear : A.valuation (z*r)≤A.valuation ω
  oct : Centered V 8
  quart : Centered W 4
  deg : L.natDegree≤6
  div : T=L+V*W
  good : Integral A.valuation (A.valuation ω) T V W L P O
  top : Top T V W L P O t c s r
  projected : ∀ i : ℕ, 4 < i ∨ i=3 → cut V i (Peak.main T V W L P O t c s r)=0

variable {A : ValuationSubring K} {ω z : K}
variable {T V W L P O : K[X]} {t c s r : K}

variable (h : Window A ω T V W L P O t c s r z)
include h

theorem Window.inv_ne : z≠0 := by
  intro e
  have f := h.inv
  rw [e,zero_mul] at f
  exact zero_ne_one f

theorem Window.normalized (i : ℕ) (hi : 4 < i ∨ i=3) :
    cut V i (Peak.Wide.cube W 1 (z*s) (z*r)) =
      z*cut V i (Peak.Wide.lower T V W L P O z 1 (z*s) (z*r))+
        z^2*c*cut V i (Peak.Wide.slope V L P z 1 (z*s) (z*r)) := by
  have m := Peak.Wide.scale_cut (T:=T) L P O z t c s r i hi.symm h.oct h.quart
  rw [h.projected i hi,mul_zero,h.inv] at m
  linear_combination m

#print axioms Window.normalized
end

section

variable {A : ValuationSubring K} {u v b : ResidueField A}
variable {D F P R q z : K}

theorem twice_main (hz : A.valuation z<1) (hq : 1≤A.valuation q)
    (d : reads A D u) (f : reads A F v) (hp : A.valuation P≤1)
    (hr : A.valuation R≤1) (e : D=2*q*F+q*z*P+z*R) :
    red A q⁻¹*u=2*v := by
  have np := zero_lt_one.trans_le hq
  have hn := A.valuation.ne_zero_iff.mp np.ne'
  have hi : A.valuation q⁻¹≤1 := by rw [map_inv₀];exact inv_le_one_of_one_le₀ hq
  have eq : q⁻¹*D=2*F+z*P+q⁻¹*(z*R) := by
    rw [e]
    linear_combination (2*F+z*P)*(inv_mul_cancel₀ hn)
  have y := (((reads.of_le hi).mul d).2)
  have zz := reads.of_lt hz
  have n := (f.twice.add (zz.mul (reads.of_le hp))).add
    ((reads.of_le hi).mul (zz.mul (reads.of_le hr)))
  simp only [zero_mul,mul_zero,add_zero] at n
  exact y.symm.trans (by rw [eq];exact n.2)

theorem unit_main (hz : A.valuation z<1) (hq : A.valuation q=1)
    (d : reads A D u) (f : reads A F v) (hp : A.valuation P≤1)
    (hr : A.valuation R≤1) (e : D=2*q*F+q*z*P+z*R) :
    u=2*red A q*v := by
  have n := ((((reads.of_le hq.le).twice.mul f).add
    (((reads.of_le hq.le).mul (reads.of_lt hz)).mul (reads.of_le hp))).add
      ((reads.of_lt hz).mul (reads.of_le hr))).2
  rw [←e,d.2] at n
  simp only [mul_zero,zero_mul,add_zero] at n
  exact n

theorem equal_read_zero (h : reads A D u) (m : A.valuation D<1) : u=0 :=
  h.2.symm.trans (reads.of_lt m).2

theorem strict_odd (hn : z≠0) (r : reads A (D/z) 0) : A.valuation D<A.valuation z := by
  have k := (red_vanish r.1).mp r.2
  rw [map_div₀] at k
  exact (div_lt_one₀ (pos_of_ne_zero (A.valuation.ne_zero_iff.mpr hn))).mp k

#print axioms twice_main
#print axioms unit_main
#print axioms strict_odd
end

end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
