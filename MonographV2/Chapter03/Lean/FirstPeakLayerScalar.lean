import FirstPeakLayerFour

/-! Algebraic elimination of the eleven regular weighted initial equations over an arbitrary characteristic-zero residue field. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.FiniteLayer
open MF25.ReflectionSixthPacket Source.Calc RatJet
open MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 7000000
set_option maxRecDepth 40000

variable {K : Type} [Field K] (v : ℕ → K)

def head0 :=
    (-18)*(v 1)*(v 3)*(v 3) +
    (4)*(v 5) +
    (-18)*(v 1)*(v 3)*(v 6) +
    (-3)*(v 1)*(v 6)*(v 6) +
    (12)*(v 3)*(v 3)*(v 11) +
    (12)*(v 3)*(v 6)*(v 11) +
    (2)*(v 6)*(v 6)*(v 11) +
    (-6)*(v 3)*(v 3)*(v 12) +
    (-6)*(v 3)*(v 6)*(v 12) +
    (-1)*(v 6)*(v 6)*(v 12)

def head1 :=
    (-1)*(v 1) +
    (6)*(v 3)*(v 3) +
    (15)*(v 3)*(v 6) +
    (-3)*(v 4)*(v 6) +
    (5)*(v 6)*(v 6) +
    (3)*(v 8)

def head2 :=
    (50)*(v 2) +
    (-60)*(v 1)*(v 3) +
    (-30)*(v 3)*(v 3)*(v 3) +
    (-30)*(v 1)*(v 6) +
    (-45)*(v 3)*(v 3)*(v 6) +
    (-30)*(v 3)*(v 6)*(v 6) +
    (-6)*(v 6)*(v 6)*(v 6) +
    (-30)*(v 6)*(v 10) +
    (40)*(v 3)*(v 11) +
    (20)*(v 6)*(v 11) +
    (-20)*(v 3)*(v 12) +
    (-10)*(v 6)*(v 12)

def head3 :=
    (-18)*(v 1) +
    (-27)*(v 3)*(v 3) +
    (9)*(v 8) +
    (10)*(v 11) +
    (-5)*(v 12)

def head4 :=
    (-10)*(v 2) +
    (18)*(v 1)*(v 3) +
    (18)*(v 3)*(v 3)*(v 3) +
    (9)*(v 1)*(v 6) +
    (-54)*(v 1)*(v 6)*(v 9) +
    (108)*(v 4)*(v 10) +
    (-12)*(v 3)*(v 11) +
    (-6)*(v 6)*(v 11) +
    (36)*(v 6)*(v 9)*(v 11) +
    (6)*(v 3)*(v 12) +
    (3)*(v 6)*(v 12) +
    (-18)*(v 6)*(v 9)*(v 12)

def head5 :=
    (-5)*(v 3) +
    (-9)*(v 4) +
    (54)*(v 4)*(v 9)

def head6 :=
    (30)*(v 1) +
    (135)*(v 3)*(v 3) +
    (-162)*(v 4)*(v 4) +
    (-270)*(v 10) +
    (1620)*(v 9)*(v 10) +
    (-20)*(v 11) +
    (10)*(v 12)

def head7 :=
    (-42)*(v 1)*(v 1) +
    (-1200)*(v 2)*(v 3) +
    (1269)*(v 1)*(v 3)*(v 3) +
    (918)*(v 3)*(v 3)*(v 3)*(v 3) +
    (-1350)*(v 2)*(v 4) +
    (1620)*(v 1)*(v 3)*(v 4) +
    (810)*(v 3)*(v 3)*(v 3)*(v 4) +
    (40)*(v 5) +
    (675)*(v 1)*(v 3)*(v 6) +
    (810)*(v 1)*(v 4)*(v 6) +
    (324)*(v 1)*(v 7) +
    (486)*(v 3)*(v 3)*(v 7) +
    (-162)*(v 7)*(v 7) +
    (2430)*(v 1)*(v 3)*(v 3)*(v 9) +
    (-540)*(v 5)*(v 9) +
    (270)*(v 1)*(v 10) +
    (-1620)*(v 3)*(v 3)*(v 10) +
    (-1620)*(v 7)*(v 10) +
    (20)*(v 1)*(v 11) +
    (-900)*(v 3)*(v 3)*(v 11) +
    (-1080)*(v 3)*(v 4)*(v 11) +
    (-450)*(v 3)*(v 6)*(v 11) +
    (-540)*(v 4)*(v 6)*(v 11) +
    (-180)*(v 7)*(v 11) +
    (-1620)*(v 3)*(v 3)*(v 9)*(v 11) +
    (10)*(v 11)*(v 11) +
    (-10)*(v 1)*(v 12) +
    (450)*(v 3)*(v 3)*(v 12) +
    (540)*(v 3)*(v 4)*(v 12) +
    (225)*(v 3)*(v 6)*(v 12) +
    (270)*(v 4)*(v 6)*(v 12) +
    (90)*(v 7)*(v 12) +
    (810)*(v 3)*(v 3)*(v 9)*(v 12) +
    (-10)*(v 11)*(v 12) +
    (-8)*(v 13) +
    (10)*(v 14)

def head8 :=
    (-2)*(v 1) +
    (-18)*(v 3)*(v 3) +
    (-81)*(v 3)*(v 4) +
    (-81)*(v 4)*(v 4) +
    (12)*(v 7) +
    (27)*(v 1)*(v 9) +
    (-162)*(v 3)*(v 3)*(v 9) +
    (-324)*(v 3)*(v 4)*(v 9) +
    (-162)*(v 7)*(v 9)

def head9 :=
    (50)*(v 2) +
    (90)*(v 1)*(v 3) +
    (405)*(v 3)*(v 3)*(v 3) +
    (162)*(v 1)*(v 4) +
    (810)*(v 3)*(v 3)*(v 4) +
    (324)*(v 3)*(v 4)*(v 4) +
    (-15)*(v 1)*(v 6) +
    (-1350)*(v 2)*(v 9) +
    (1620)*(v 1)*(v 3)*(v 9) +
    (810)*(v 3)*(v 3)*(v 3)*(v 9) +
    (648)*(v 1)*(v 4)*(v 9) +
    (540)*(v 1)*(v 6)*(v 9) +
    (-810)*(v 3)*(v 10) +
    (-1080)*(v 4)*(v 10) +
    (-3240)*(v 3)*(v 9)*(v 10) +
    (-30)*(v 3)*(v 11) +
    (-54)*(v 4)*(v 11) +
    (10)*(v 6)*(v 11) +
    (-1080)*(v 3)*(v 9)*(v 11) +
    (-756)*(v 4)*(v 9)*(v 11) +
    (-360)*(v 6)*(v 9)*(v 11) +
    (-5)*(v 6)*(v 12) +
    (540)*(v 3)*(v 9)*(v 12) +
    (540)*(v 4)*(v 9)*(v 12) +
    (180)*(v 6)*(v 9)*(v 12)

def head10 :=
    (-42)*(v 1) +
    (27)*(v 3)*(v 3) +
    (-162)*(v 4)*(v 4) +
    (72)*(v 7) +
    (972)*(v 1)*(v 9) +
    (1458)*(v 3)*(v 3)*(v 9) +
    (-972)*(v 7)*(v 9) +
    (90)*(v 10) +
    (-3240)*(v 9)*(v 10) +
    (20)*(v 11) +
    (-540)*(v 9)*(v 11) +
    (-10)*(v 12) +
    (270)*(v 9)*(v 12)

def Heads := head0 v=0 ∧
    head1 v=0 ∧
    head2 v=0 ∧
    head3 v=0 ∧
    head4 v=0 ∧
    head5 v=0 ∧
    head6 v=0 ∧
    head7 v=0 ∧
    head8 v=0 ∧
    head9 v=0 ∧
    head10 v=0


variable [CharZero K]

theorem last_four (x r c : K)
    (a : poly0 0 x r c=0) (b : poly1 0 x r c=0)
    (d : poly2 0 x r c=0) (f : poly3 0 x r c=0) : x=0 ∧ r=0 := by
  unfold poly0 at a
  unfold poly1 at b
  unfold poly2 at d
  unfold poly3 at f
  have e : 54*c*r-9*r-x^2=0 := by linear_combination b/750
  have k : -108*c*r-27*c*x^2+3*r+x^2=0 := by linear_combination f/250
  have z : x=0 := by
    by_contra hn
    have p : (90*c*x^2-10*r-7*x^2)*x=0 := by linear_combination a/225
    have q : (-270*c*r+36*c*x^2+10*r-3*x^2)*x=0 := by linear_combination d/75
    have j := (mul_eq_zero.mp p).resolve_right hn
    have l := (mul_eq_zero.mp q).resolve_right hn
    exact pow_ne_zero 2 hn (by linear_combination (-33*j+56*e+36*l-62*k)/5)
  rw [z] at e k
  exact ⟨z,by linear_combination -(2*e+k)/15⟩

theorem first_equations (h : Heads v) :
    v 4=0 ∧ v 3=0 ∧ v 6=0 ∧ v 10=0 ∧ v 1=(2*v 11-v 12)/3 ∧
      v 8=v 1/3 ∧ v 2=0 := by
  obtain ⟨_,a1,a2,a3,a4,a5,a6,_,a8,a9,a10⟩ := h
  unfold head1 at a1
  unfold head2 at a2
  unfold head3 at a3
  unfold head4 at a4
  unfold head5 at a5
  unfold head6 at a6
  unfold head8 at a8
  unfold head9 at a9
  unfold head10 at a10
  have eu : v 8=v 1/3-2*v 3^2-5*v 3*v 6+v 4*v 6-5*v 6^2/3 := by
    linear_combination a1/3
  rw [eu] at a3
  have ea : v 1= -3*v 3^2-3*v 3*v 6+3*v 4*v 6/5-v 6^2+(2*v 11-v 12)/3 := by
    linear_combination -a3/15
  rw [ea] at a2
  have eb : v 2= -3*v 3^3-9*v 3^2*v 6/2+18*v 3*v 4*v 6/25-12*v 3*v 6^2/5+
      9*v 4*v 6^2/25-12*v 6^3/25+3*v 6*v 10/5 := by
    linear_combination a2/50
  have ed : v 3=(54*v 9-9)*v 4/5 := by linear_combination -a5/5
  rw [ea,eb,ed] at a4 a9
  rw [ea,ed] at a6 a8 a10
  rw [ed] at a5
  have q0 : poly0 (v 4) (v 6) (v 10) (v 9)=0 := by
    unfold poly0
    linear_combination 375*a4
  have q1 : poly1 (v 4) (v 6) (v 10) (v 9)=0 := by
    unfold poly1
    linear_combination 25*a6
  have q2 : poly2 (v 4) (v 6) (v 10) (v 9)=0 := by
    unfold poly2
    linear_combination 25*a9-150*(v 12-v 11)*a5
  have q3 : poly3 (v 4) (v 6) (v 10) (v 9)=0 := by
    unfold poly3
    linear_combination 25*a10/3-50*a8
  have s := no_shift _ _ _ _ q0 q1 q2 q3
  rw [s] at q0 q1 q2 q3
  obtain ⟨x,r⟩ := last_four _ _ _ q0 q1 q2 q3
  have d : v 3=0 := by rw [ed,s];ring
  rw [s,x,d] at eu ea eb
  exact ⟨s,d,x,r,by linear_combination ea,by linear_combination eu,by linear_combination eb⟩

theorem leading (h : Heads v) :
    v 4=0 ∧ v 3=0 ∧ v 6=0 ∧ v 10=0 ∧ v 1=(2*v 11-v 12)/3 ∧
      v 8=v 1/3 ∧ v 2=0 ∧ v 5=0 ∧
      972*(v 7-(2*v 11-v 12)/18)^2=
        -48*v 13-5*v 12^2-40*v 12*v 11+60*v 14+40*v 11^2 := by
  obtain ⟨s,d,x,r,a,u,b⟩ := first_equations v h
  obtain ⟨k,_,_,_,_,_,_,p,_⟩ := h
  unfold head0 at k
  rw [d,x] at k
  have g : v 5=0 := by linear_combination k/4
  unfold head7 at p
  rw [s,d,x,r,a,b,g] at p
  exact ⟨s,d,x,r,a,u,b,g,by linear_combination -6*p⟩

#print axioms last_four
#print axioms first_equations
#print axioms leading
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.FiniteLayer
