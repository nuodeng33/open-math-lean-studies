import FirstPeakPoleLayerLast
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import FirstPeakPoleLayerLeading

/-! The terminal combinations eliminate the three dependent leading entries. The remaining linear obstruction involves genuine independent labels. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Weighted
open MF25.ReflectionSixthPacket Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 62000000
set_option maxRecDepth 65000


variable {K : Type} [Field K] [CharZero K] (w : ℕ → K)

structure Ending (w : ℕ → K) (z : Fin 16 → K) : Prop where
  unit : w 0=1
  s : w 4=0
  r : w 10=0
  eta : w 16=0
  row0 : z 0=0
  row2 : z 2=0
  row3 : z 3=0
  small : z 15=0
  left : z 8*z 13-z 9*z 12=0
  right : z 10*z 13-z 9*z 14=0
  result : ∀ i, z i=value w (filter .inner .meeting false i)

def solvedB := (
    (140)*w 11^3 +
    (-210)*w 11^2*w 12 +
    (60)*w 11*w 12^2 +
    (5)*w 12^3 +
    (-252)*w 11*w 13 +
    (180)*w 12*w 13 +
    (180)*w 11*w 14 +
    (-90)*w 12*w 14 +
    (108)*w 15 +
    (-135)*w 18)/675

def solvedD := (
    (-3)*w 6 +
    (-1)*w 11^2 +
    (-2)*w 11*w 12 +
    (2)*w 12^2 +
    (6)*w 13 +
    (-3)*w 14)/9

def solvedA := (
    (-270)*w 6^2 +
    (-490)*w 11^4 +
    (2240)*w 11^3*w 12 +
    (-2490)*w 11^2*w 12^2 +
    (650)*w 11*w 12^3 +
    (65)*w 12^4 +
    (-2052)*w 11*w 12*w 13 +
    (1620)*w 12^2*w 13 +
    (756)*w 13^2 +
    (-540)*w 11^2*w 14 +
    (2160)*w 11*w 12*w 14 +
    (-1080)*w 12^2*w 14 +
    (-1080)*w 13*w 14 +
    (270)*w 14^2 +
    (432)*w 11*w 15 +
    (108)*w 12*w 15 +
    (-648)*w 17 +
    (270)*w 11*w 18 +
    (-945)*w 12*w 18 +
    (810)*w 20)/810

def relation :=
    (19600)*w 11^6 +
    (-58800)*w 11^5*w 12 +
    (36600)*w 11^4*w 12^2 +
    (24800)*w 11^3*w 12^3 +
    (-22800)*w 11^2*w 12^4 +
    (600)*w 11*w 12^5 +
    (25)*w 12^6 +
    (-70560)*w 11^4*w 13 +
    (117360)*w 11^3*w 12*w 13 +
    (30240)*w 11^2*w 12^2*w 13 +
    (-87840)*w 11*w 12^3*w 13 +
    (11520)*w 12^4*w 13 +
    (117936)*w 11^2*w 13^2 +
    (64800)*w 11*w 12*w 13^2 +
    (-210600)*w 12^2*w 13^2 +
    (-217728)*w 13^3 +
    (147600)*w 11^4*w 14 +
    (-295200)*w 11^3*w 12*w 14 +
    (108000)*w 11^2*w 12^2*w 14 +
    (39600)*w 11*w 12^3*w 14 +
    (-900)*w 12^4*w 14 +
    (-557280)*w 11^2*w 13*w 14 +
    (576720)*w 11*w 12*w 13*w 14 +
    (25920)*w 12^2*w 13*w 14 +
    (583200)*w 13^2*w 14 +
    (226800)*w 11^2*w 14^2 +
    (-226800)*w 11*w 12*w 14^2 +
    (-16200)*w 12^2*w 14^2 +
    (-466560)*w 13*w 14^2 +
    (97200)*w 14^3 +
    (-47520)*w 11^3*w 15 +
    (-84240)*w 11^2*w 12*w 15 +
    (110160)*w 11*w 12^2*w 15 +
    (30240)*w 12^3*w 15 +
    (365472)*w 11*w 13*w 15 +
    (-194400)*w 12*w 13*w 15 +
    (38880)*w 11*w 14*w 15 +
    (-252720)*w 12*w 14*w 15 +
    (-198288)*w 15^2 +
    (-155520)*w 11^2*w 17 +
    (155520)*w 11*w 12*w 17 +
    (19440)*w 12^2*w 17 +
    (186624)*w 13*w 17 +
    (-233280)*w 14*w 17 +
    (253800)*w 11^3*w 18 +
    (-283500)*w 11^2*w 12*w 18 +
    (32400)*w 11*w 12^2*w 18 +
    (-13500)*w 12^3*w 18 +
    (-690120)*w 11*w 13*w 18 +
    (476280)*w 12*w 13*w 18 +
    (243000)*w 11*w 14*w 18 +
    (24300)*w 12*w 14*w 18 +
    (495720)*w 15*w 18 +
    (-309825)*w 18^2 +
    (194400)*w 11^2*w 20 +
    (-194400)*w 11*w 12*w 20 +
    (-24300)*w 12^2*w 20 +
    (-233280)*w 13*w 20 +
    (291600)*w 14*w 20


variable {z : Fin 16 → K} (e : Ending w z)
include e

theorem terminal : relation w=0 := by
  have eq0 := (resultLast0 w e.unit).symm
  rw [←e.result] at eq0
  have eq2 := (resultLast2 w e.unit).symm
  rw [←e.result] at eq2
  have eq3 := (resultLast3 w e.unit).symm
  rw [←e.result] at eq3
  have eq8 := (resultLast8 w e.unit).symm
  rw [←e.result] at eq8
  have eq9 := (resultLast9 w e.unit).symm
  rw [←e.result] at eq9
  have eq10 := (resultLast10 w e.unit).symm
  rw [←e.result] at eq10
  have eq12 := (resultLast12 w e.unit).symm
  rw [←e.result] at eq12
  have eq13 := (resultLast13 w e.unit).symm
  rw [←e.result] at eq13
  have eq14 := (resultLast14 w e.unit).symm
  rw [←e.result] at eq14
  have eq15 := (resultLast15 w e.unit).symm
  rw [←e.result] at eq15

  unfold higherP0 at eq0
  rw [e.row0] at eq0
  have g : w 5=0 := by linear_combination eq0/2
  have m : 7*((lastP8 w/12150)*(lastP13 w/1350)-(higherP9 w/4860)*(lastP12 w/3))-
      30*((lastP10 w/48600)*(lastP13 w/1350)-(higherP9 w/4860)*(lastP14 w/4050))=0 := by
    rw [eq8,eq13,eq9,eq12,eq10,eq14]
    linear_combination 7*e.left-30*e.right
  unfold lastP2 at eq2
  unfold lastP15 at eq15
  unfold lastP3 at eq3
  rw [e.row2,g,e.eta] at eq2
  rw [e.small,g,e.s] at eq15
  have b : w 2=solvedB w := by unfold solvedB;linear_combination eq2/3375
  have d : w 3=solvedD w := by unfold solvedD;linear_combination -eq15/45
  rw [e.row3,g,e.s,e.eta,b,d] at eq3
  have a : w 1=solvedA w := by
    unfold solvedA
    unfold solvedD solvedB at eq3
    linear_combination -eq3/450
  unfold lastP8 lastP13 higherP9 lastP12 lastP10 lastP14 at m
  rw [g,e.s,e.r,e.eta,b,d,a] at m
  unfold solvedB solvedD solvedA at m
  unfold relation
  linear_combination 1968300*m

#print axioms terminal
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Weighted

/-! The cleared numerator contains the monomial 25 times Y₂₇ to the sixth power. Only the assertion that Y₂₉ is a nonzero independent label is used for clearing denominators. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Weighted
open MF25.ReflectionSixthPacket Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 62000000
set_option maxRecDepth 65000


open MvPolynomial
def numerator {R : Type} [CommRing R] (y : Fin 31 → R) :=
    (25)*y 27^6 +
    (-900)*y 25*y 27^4*y 29 +
    (-16200)*y 25^2*y 27^2*y 29^2 +
    (-13500)*y 23*y 27^3*y 29^2 +
    (11520)*y 27^4*y 28*y 29^2 +
    (97200)*y 25^3*y 29^3 +
    (24300)*y 23*y 25*y 27*y 29^3 +
    (-24300)*y 21*y 27^2*y 29^3 +
    (30240)*y 26*y 27^3*y 29^3 +
    (25920)*y 25*y 27^2*y 28*y 29^3 +
    (-309825)*y 23^2*y 29^4 +
    (291600)*y 21*y 25*y 29^4 +
    (-252720)*y 25*y 26*y 27*y 29^4 +
    (19440)*y 24*y 27^2*y 29^4 +
    (-466560)*y 25^2*y 28*y 29^4 +
    (476280)*y 23*y 27*y 28*y 29^4 +
    (-210600)*y 27^2*y 28^2*y 29^4 +
    (-233280)*y 24*y 25*y 29^5 +
    (495720)*y 23*y 26*y 29^5 +
    (-233280)*y 21*y 28*y 29^5 +
    (-194400)*y 26*y 27*y 28*y 29^5 +
    (583200)*y 25*y 28^2*y 29^5 +
    (-198288)*y 26^2*y 29^6 +
    (186624)*y 24*y 28*y 29^6 +
    (-217728)*y 28^3*y 29^6 +
    (600)*y 27^5*y 29*y 30 +
    (39600)*y 25*y 27^3*y 29^2*y 30 +
    (-226800)*y 25^2*y 27*y 29^3*y 30 +
    (32400)*y 23*y 27^2*y 29^3*y 30 +
    (-87840)*y 27^3*y 28*y 29^3*y 30 +
    (243000)*y 23*y 25*y 29^4*y 30 +
    (-194400)*y 21*y 27*y 29^4*y 30 +
    (110160)*y 26*y 27^2*y 29^4*y 30 +
    (576720)*y 25*y 27*y 28*y 29^4*y 30 +
    (38880)*y 25*y 26*y 29^5*y 30 +
    (155520)*y 24*y 27*y 29^5*y 30 +
    (-690120)*y 23*y 28*y 29^5*y 30 +
    (64800)*y 27*y 28^2*y 29^5*y 30 +
    (365472)*y 26*y 28*y 29^6*y 30 +
    (-22800)*y 27^4*y 29^2*y 30^2 +
    (108000)*y 25*y 27^2*y 29^3*y 30^2 +
    (226800)*y 25^2*y 29^4*y 30^2 +
    (-283500)*y 23*y 27*y 29^4*y 30^2 +
    (30240)*y 27^2*y 28*y 29^4*y 30^2 +
    (194400)*y 21*y 29^5*y 30^2 +
    (-84240)*y 26*y 27*y 29^5*y 30^2 +
    (-557280)*y 25*y 28*y 29^5*y 30^2 +
    (-155520)*y 24*y 29^6*y 30^2 +
    (117936)*y 28^2*y 29^6*y 30^2 +
    (24800)*y 27^3*y 29^3*y 30^3 +
    (-295200)*y 25*y 27*y 29^4*y 30^3 +
    (253800)*y 23*y 29^5*y 30^3 +
    (117360)*y 27*y 28*y 29^5*y 30^3 +
    (-47520)*y 26*y 29^6*y 30^3 +
    (36600)*y 27^2*y 29^4*y 30^4 +
    (147600)*y 25*y 29^5*y 30^4 +
    (-70560)*y 28*y 29^6*y 30^4 +
    (-58800)*y 27*y 29^5*y 30^5 +
    (19600)*y 29^6*y 30^6

theorem numerator_nonzero :
    (numerator MvPolynomial.X : MvPolynomial (Fin 31) ℚ)≠0 := by
  intro e
  let y : Fin 31 → ℚ := fun j => if j=27 then 1 else 0
  have v := congrArg (aeval y) e
  norm_num [numerator,y] at v

variable {K : Type} [Field K] [CharZero K] (y : Fin 31 → K)
    (hy : AlgebraicIndependent ℚ y)
include hy

theorem forbidden : numerator y≠0 := by
  have h : Function.Injective (aeval y : MvPolynomial (Fin 31) ℚ →ₐ[ℚ] K) := hy
  have e := (map_ne_zero_iff _ h).mpr numerator_nonzero
  simpa only [numerator,map_add,map_mul,map_pow,map_neg,map_ofNat,aeval_X] using e

theorem obstruction (w : ℕ → K) (h : relation w=0)
    (v11 : w 11=y 30)
    (v12 : w 12=y 27/y 29)
    (v13 : w 13=y 28)
    (v14 : w 14=y 25/y 29)
    (v15 : w 15=y 26)
    (v17 : w 17=y 24)
    (v18 : w 18=y 23/y 29)
    (v20 : w 20=y 21/y 29)

    : False := by
  have nz : y 29≠0 := hy.ne_zero 29
  apply forbidden y hy
  unfold relation at h
  rw [v11,v12,v13,v14,v15,v17,v18,v20] at h
  unfold numerator
  linear_combination (norm := (field_simp;ring)) (y 29)^6*h

#print axioms numerator_nonzero
#print axioms forbidden
#print axioms obstruction
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Weighted

/-! The same four scalar equalities hold throughout the two intermediate bands, including their common edge. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Weighted
open MF25.ReflectionSixthPacket Source.Calc RatJet
open MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 4600000
set_option maxRecDepth 48000
variable {F : Type} [Field F] [CharZero F]

structure Common (w : ℕ → F) (z : Fin 16 → F) : Prop where
  g : 3*z 0=higherP0 w
  principal : 4860*z 9=higherP9 w

structure Center (w : ℕ → F) (z : Fin 16 → F) : Prop extends Common w z where
  upper : 3*z 1=outsideP1 w
  third : 15*z 3=outsideP3 w
  slope : 3*z 6=outsideP6 w
  fine : z 12=outsideP12 w
  last : 15*z 15=outsideP15 w

variable (w : ℕ → F) (z : Fin 16 → F)

theorem higher_read (one : w 0=1)
    (e : ∀ i, z i=value w (filter .meeting .outer true i)) : Center w z := by
  have a : Common w z := by
    constructor
    · rw [e];exact resultHigher0 _ one
    · rw [e];exact resultHigher9 _ one
  refine ⟨a,?_,?_,?_,?_,?_⟩
  · rw [e];exact resultHigher1 _ one
  · rw [e];exact resultHigher3 _ one
  · rw [e];exact resultHigher6 _ one
  · rw [e];simpa only [one_mul] using resultHigher12 _ one
  rw [e];exact resultHigher15 _ one

theorem joint_read (one : w 0=1)
    (e : ∀ i, z i=value w (filter .meeting .outer false i)) : Center w z := by
  have a : Common w z := by
    constructor
    · rw [e];exact resultJoint0 _ one
    · rw [e];exact resultJoint9 _ one
  refine ⟨a,?_,?_,?_,?_,?_⟩
  · rw [e];exact resultJoint1 _ one
  · rw [e];exact resultJoint3 _ one
  · rw [e];exact resultJoint6 _ one
  · rw [e];simpa only [one_mul] using resultJoint12 _ one
  rw [e];exact resultJoint15 _ one

theorem lower_read (one : w 0=1)
    (e : ∀ i, z i=value w (filter .inner .meeting true i)) : Center w z := by
  have a : Common w z := by
    constructor
    · rw [e];exact resultLower0 _ one
    · rw [e];exact resultLower9 _ one
  refine ⟨a,?_,?_,?_,?_,?_⟩
  · rw [e];exact resultLower1 _ one
  · rw [e];exact resultLower3 _ one
  · rw [e];exact resultLower6 _ one
  · rw [e];simpa only [one_mul] using resultLower12 _ one
  rw [e];exact resultLower15 _ one

theorem last_read (one : w 0=1)
    (e : ∀ i, z i=value w (filter .inner .meeting false i)) : Common w z := by
  have a : Common w z := by
    constructor
    · rw [e];exact resultLast0 _ one
    · rw [e];exact resultLast9 _ one
  exact a

def linearForm (m n p q : F) := 40*m^2-40*m*n-5*n^2-48*p+60*q

omit [CharZero F] in
theorem index_nonzero (h : Common w z) (e : z 0=0)
    (k : linearForm (w 11) (w 12) (w 13) (w 14)≠0) : z 9≠0 := by
  intro t
  have a := h.g
  have b := h.principal
  rw [e,higherP0] at a
  rw [t,higherP9] at b
  apply k
  unfold linearForm
  linear_combination 120*a-b

def vanishing (w : ℕ → F) :=
  w 1=0 ∧ w 3=0 ∧ w 4=0 ∧ w 5=0 ∧ w 6=0 ∧ w 7=0 ∧ w 8=0 ∧ w 10=0

theorem central_zero (h : Center w z) (m : Base w z) (k : z 12=0) (j : z 15=0) :
    vanishing w := by
  obtain ⟨a,d,x⟩ := zero_pair w m.shift (h.third.symm.trans (by rw [m.q3,mul_zero]))
    (h.fine.symm.trans k) (h.last.symm.trans (by rw [j,mul_zero]))
  have g := h.g
  have t := h.slope
  have v := h.upper
  rw [higherP0,m.q0] at g
  rw [outsideP1,m.q1,a,d,x] at v
  rw [outsideP6,m.sixth,a,d] at t
  exact ⟨a,d,m.shift,by linear_combination -g/2,x,by linear_combination t/6,
    by linear_combination -v/3,m.linear⟩

theorem higher_b (h : vanishing w) (r : Base w z)
    (e : ∀ i, z i=value w (filter .meeting .outer true i)) : w 2=0 := by
  have q := resultHigher2 w r.one
  obtain ⟨a,d,_,_,x,_⟩ := h
  rw [←e,r.q2,outsideP2,a,d,x] at q
  linear_combination -q/50

#print axioms index_nonzero
#print axioms central_zero
#print axioms higher_b
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Weighted
