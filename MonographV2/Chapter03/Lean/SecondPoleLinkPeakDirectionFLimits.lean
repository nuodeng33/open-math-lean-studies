import SecondPoleLinkPeakDirectionFHeads
import SecondPoleLinkPeakDirectionFElim
import SecondPoleLinkPeakDirectionCResolve
import SecondPoleLinkPeakDirectionFArchive
import SecondPoleLinkPeakDirectionShiftBounds
import SecondPoleLinkPeakDirectionPins

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.Balanced (Term Codes evalTerms termEval decode key_prod)
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 65000

open IsLocalRing
open MultiplicationBudget.BReflection.Balanced (ground ground_lift ground_small)

open Endpoints
namespace FCorner

open MultiplicationBudget.BReflection.Balanced (ground_one)
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {V : Valuation K Γ} {x : Fin 13→K} [CharP (ResidueField V.valuationSubring) 31]
def valP0 {F : Type} [CommRing F] (y : Fin 13→F) : F :=
  14*y 0*y 2^2+14*y 0*y 2*y 3+23*y 0*y 3^2+21*y 11
#print axioms valP0
theorem estimateP0 (h : Base x) (p : Scaling V weights x) :
    Leads p 4 (readPoly x (code 0)) (valP0 p.head) := by
  have e := p.lead (code 0) 4 (by decide +kernel)
  have u : slice (code 0) weights 4=[⟨-311040,1,0,2,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨-311040,1,0,1,1,0,0,0,0,0,0,0,0,0⟩,
    ⟨-51840,1,0,0,2,0,0,0,0,0,0,0,0,0⟩,
    ⟨69120,0,0,0,0,1,0,0,0,0,0,0,1,0⟩] := by decide +kernel
  have t : readPoly p.head (slice (code 0) weights 4)=valP0 p.head := by
    rw [u]
    have q4 : p.head 4=1 := by rw [p.zero_weight 4 rfl,h.f,ground_one]
    have h31 : (31:ResidueField V.valuationSubring)=0 := by simpa using CharP.cast_eq_zero (ResidueField V.valuationSubring) 31
    norm_num [readPoly,upto,valP0,q4]
    linear_combination -(10034*p.head 0*p.head 2^2+10034*p.head 0*p.head 2*p.head 3+1673*p.head 0*p.head 3^2-2229*p.head 11)*h31
  rw [t] at e
  exact e
#print axioms estimateP0

def valP1 {F : Type} [CommRing F] (y : Fin 13→F) : F :=
  1*y 2^2+18*y 2*y 3+6*y 3^2+5*y 0+16*y 6+15*y 3*y 7
#print axioms valP1
theorem estimateP1 (h : Base x) (p : Scaling V weights x) :
    Leads p 2 (readPoly x (code 1)) (valP1 p.head) := by
  have e := p.lead (code 1) 2 (by decide +kernel)
  have u : slice (code 1) weights 2=[⟨207360,0,0,2,0,1,0,0,0,0,0,0,0,0⟩,
    ⟨518400,0,0,1,1,1,0,0,0,0,0,0,0,0⟩,
    ⟨172800,0,0,0,2,1,0,0,0,0,0,0,0,0⟩,
    ⟨-34560,1,1,0,0,2,0,0,0,0,0,0,0,0⟩,
    ⟨103680,0,0,0,0,1,0,1,0,0,0,0,0,0⟩,
    ⟨-103680,0,0,0,1,0,0,0,1,0,0,0,0,0⟩] := by decide +kernel
  have t : readPoly p.head (slice (code 1) weights 2)=valP1 p.head := by
    rw [u]
    have q1 : p.head 1=1 := by rw [p.zero_weight 1 rfl,h.l,ground_one]
    have q4 : p.head 4=1 := by rw [p.zero_weight 4 rfl,h.f,ground_one]
    have h31 : (31:ResidueField V.valuationSubring)=0 := by simpa using CharP.cast_eq_zero (ResidueField V.valuationSubring) 31
    norm_num [readPoly,upto,valP1,q1,q4]
    linear_combination -(-6689*p.head 2^2-16722*p.head 2*p.head 3-5574*p.head 3^2+1115*p.head 0-3344*p.head 6+3345*p.head 3*p.head 7)*h31
  rw [t] at e
  exact e
#print axioms estimateP1

def valP2 {F : Type} [CommRing F] (y : Fin 13→F) : F :=
  15*y 2^3+7*y 2^2*y 3+15*y 2*y 3^2+3*y 3^3+30*y 0*y 2+15*y 0*y 3+6*y 10+15*y 3*y 12
#print axioms valP2
theorem estimateP2 (h : Base x) (p : Scaling V weights x) :
    Leads p 3 (readPoly x (code 2)) (valP2 p.head) := by
  have l : TCorner.low (code 2) weights 3=[⟨-4320,0,0,0,0,2,0,0,0,0,1,0,0,0⟩,
    ⟨4320,0,1,0,0,2,0,0,0,0,0,0,0,0⟩] := by decide +kernel
  have z : readPoly x (TCorner.low (code 2) weights 3)=0 := by
    rw [l]
    simp only [readPoly,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,upto]
    rw [h.l,h.f,h.w]
    ring
  have e := read_initial p z
  have u : slice (code 2) weights 3=[⟨-103680,0,0,3,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨-155520,0,0,2,1,0,0,0,0,0,0,0,0,0⟩,
    ⟨-103680,0,0,1,2,0,0,0,0,0,0,0,0,0⟩,
    ⟨-20736,0,0,0,3,0,0,0,0,0,0,0,0,0⟩,
    ⟨-207360,1,1,1,0,1,0,0,0,0,0,0,0,0⟩,
    ⟨-103680,1,1,0,1,1,0,0,0,0,0,0,0,0⟩,
    ⟨172800,0,1,0,0,2,0,0,0,0,0,1,0,0⟩,
    ⟨-103680,0,0,0,1,0,0,0,0,0,0,0,0,1⟩] := by decide +kernel
  have t : readPoly p.head (slice (code 2) weights 3)=valP2 p.head := by
    rw [u]
    have q1 : p.head 1=1 := by rw [p.zero_weight 1 rfl,h.l,ground_one]
    have q4 : p.head 4=1 := by rw [p.zero_weight 4 rfl,h.f,ground_one]
    have h31 : (31:ResidueField V.valuationSubring)=0 := by simpa using CharP.cast_eq_zero (ResidueField V.valuationSubring) 31
    norm_num [readPoly,upto,valP2,q1,q4]
    linear_combination -(3345*p.head 2^3+5017*p.head 2^2*p.head 3+3345*p.head 2*p.head 3^2+669*p.head 3^3+6690*p.head 0*p.head 2+3345*p.head 0*p.head 3-5574*p.head 10+3345*p.head 3*p.head 12)*h31
  rw [t] at e
  exact e
#print axioms estimateP2

def valP3 {F : Type} [CommRing F] (y : Fin 13→F) : F :=
  17*y 0+5*y 2^2+21*y 2*y 3+7*y 3^2+26*y 6+2*y 3*y 7
#print axioms valP3
theorem estimateP3 (h : Base x) (p : Scaling V weights x) :
    Leads p 2 (readPoly x (code 3)) (valP3 p.head) := by
  have e := p.lead (code 3) 2 (by decide +kernel)
  have u : slice (code 3) weights 2=[⟨-12960,1,0,0,0,2,0,0,0,0,1,0,0,0⟩,
    ⟨-88128,0,0,2,0,1,0,0,0,0,0,0,0,0⟩,
    ⟨-64800,0,0,1,1,1,0,0,0,0,0,0,0,0⟩,
    ⟨-21600,0,0,0,2,1,0,0,0,0,0,0,0,0⟩,
    ⟨-24192,1,1,0,0,2,0,0,0,0,0,0,0,0⟩,
    ⟨7776,0,0,0,0,1,0,1,0,0,0,0,0,0⟩,
    ⟨12960,0,0,0,1,0,0,0,1,0,0,0,0,0⟩] := by decide +kernel
  have t : readPoly p.head (slice (code 3) weights 2)=valP3 p.head := by
    rw [u]
    have q1 : p.head 1=1 := by rw [p.zero_weight 1 rfl,h.l,ground_one]
    have q4 : p.head 4=1 := by rw [p.zero_weight 4 rfl,h.f,ground_one]
    have q9 : p.head 9=1 := by rw [p.zero_weight 9 rfl,h.w,ground_one]
    have h31 : (31:ResidueField V.valuationSubring)=0 := by simpa using CharP.cast_eq_zero (ResidueField V.valuationSubring) 31
    norm_num [readPoly,upto,valP3,q1,q4,q9]
    linear_combination -(1199*p.head 0+2843*p.head 2^2+2091*p.head 2*p.head 3+697*p.head 3^2-250*p.head 6-418*p.head 3*p.head 7)*h31
  rw [t] at e
  exact e
#print axioms estimateP3

def valD4 {F : Type} [CommRing F] (y : Fin 13→F) : F :=
  15*y 0*y 3
#print axioms valD4
theorem estimateD4 (p : Scaling V weights x) :
    Leads p 3 (readPoly x (slope 4)) (valD4 p.head) := by
  have e := p.lead (slope 4) 3 (by decide +kernel)
  have u : slice (slope 4) weights 3=[⟨-103680,1,0,0,1,0,0,0,0,0,0,0,0,0⟩] := by decide +kernel
  have t : readPoly p.head (slice (slope 4) weights 3)=valD4 p.head := by
    rw [u]
    have h31 : (31:ResidueField V.valuationSubring)=0 := by simpa using CharP.cast_eq_zero (ResidueField V.valuationSubring) 31
    norm_num [readPoly,upto,valD4]
    linear_combination -(3345*p.head 0*p.head 3)*h31
  rw [t] at e
  exact e
#print axioms estimateD4

def valD5 {F : Type} [CommRing F] (y : Fin 13→F) : F :=
  1*y 7
#print axioms valD5
theorem estimateD5 (p : Scaling V weights x) :
    Leads p 1 (readPoly x (slope 5)) (valD5 p.head) := by
  have e := p.lead (slope 5) 1 (by decide +kernel)
  have u : slice (slope 5) weights 1=[⟨207360,0,0,0,0,0,0,0,1,0,0,0,0,0⟩] := by decide +kernel
  have t : readPoly p.head (slice (slope 5) weights 1)=valD5 p.head := by
    rw [u]
    have h31 : (31:ResidueField V.valuationSubring)=0 := by simpa using CharP.cast_eq_zero (ResidueField V.valuationSubring) 31
    norm_num [readPoly,upto,valD5]
    linear_combination -(-6689*p.head 7)*h31
  rw [t] at e
  exact e
#print axioms estimateD5

def valD6 {F : Type} [CommRing F] (y : Fin 13→F) : F :=
  1*y 12
#print axioms valD6
theorem estimateD6 (p : Scaling V weights x) :
    Leads p 2 (readPoly x (slope 6)) (valD6 p.head) := by
  have e := p.lead (slope 6) 2 (by decide +kernel)
  have u : slice (slope 6) weights 2=[⟨207360,0,0,0,0,0,0,0,0,0,0,0,0,1⟩] := by decide +kernel
  have t : readPoly p.head (slice (slope 6) weights 2)=valD6 p.head := by
    rw [u]
    have h31 : (31:ResidueField V.valuationSubring)=0 := by simpa using CharP.cast_eq_zero (ResidueField V.valuationSubring) 31
    norm_num [readPoly,upto,valD6]
    linear_combination -(-6689*p.head 12)*h31
  rw [t] at e
  exact e
#print axioms estimateD6

def valD8 {F : Type} [CommRing F] (y : Fin 13→F) : F :=
  30*y 2^2+26*y 0+30*y 5+29*y 2*y 7
#print axioms valD8
theorem estimateD8 (h : Base x) (p : Scaling V weights x) :
    Leads p 2 (readPoly x (slope 8)) (valD8 p.head) := by
  have e := p.lead (slope 8) 2 (by decide +kernel)
  have u : slice (slope 8) weights 2=[⟨-207360,0,0,2,0,1,0,0,0,0,0,0,0,0⟩,
    ⟨34560,1,1,0,0,2,0,0,0,0,0,0,0,0⟩,
    ⟨-207360,0,0,0,0,1,1,0,0,0,0,0,0,0⟩,
    ⟨-414720,0,0,1,0,0,0,0,1,0,0,0,0,0⟩] := by decide +kernel
  have t : readPoly p.head (slice (slope 8) weights 2)=valD8 p.head := by
    rw [u]
    have q1 : p.head 1=1 := by rw [p.zero_weight 1 rfl,h.l,ground_one]
    have q4 : p.head 4=1 := by rw [p.zero_weight 4 rfl,h.f,ground_one]
    have h31 : (31:ResidueField V.valuationSubring)=0 := by simpa using CharP.cast_eq_zero (ResidueField V.valuationSubring) 31
    norm_num [readPoly,upto,valD8,q1,q4]
    linear_combination -(6690*p.head 2^2-1114*p.head 0+6690*p.head 5+13379*p.head 2*p.head 7)*h31
  rw [t] at e
  exact e
#print axioms estimateD8

def valD9 {F : Type} [CommRing F] (y : Fin 13→F) : F :=
  19*y 0*y 7+16*y 2^3+1*y 0*y 2+21*y 0*y 3+25*y 10+29*y 2*y 12
#print axioms valD9
theorem estimateD9 (h : Base x) (p : Scaling V weights x) :
    Leads p 3 (readPoly x (slope 9)) (valD9 p.head) := by
  have l : TCorner.low (slope 9) weights 3=[⟨4320,0,0,0,0,2,0,0,0,0,1,0,0,0⟩,
    ⟨-4320,0,1,0,0,2,0,0,0,0,0,0,0,0⟩] := by decide +kernel
  have z : readPoly x (TCorner.low (slope 9) weights 3)=0 := by
    rw [l]
    simp only [readPoly,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,upto]
    rw [h.l,h.f,h.w]
    ring
  have e := read_initial p z
  have u : slice (slope 9) weights 3=[⟨51840,1,0,0,0,0,0,0,1,0,1,0,0,0⟩,
    ⟨103680,0,0,3,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨207360,1,1,1,0,1,0,0,0,0,0,0,0,0⟩,
    ⟨69120,1,1,0,1,1,0,0,0,0,0,0,0,0⟩,
    ⟨-172800,0,1,0,0,2,0,0,0,0,0,1,0,0⟩,
    ⟨31104,1,1,0,0,0,0,0,1,0,0,0,0,0⟩,
    ⟨-414720,0,0,1,0,0,0,0,0,0,0,0,0,1⟩] := by decide +kernel
  have t : readPoly p.head (slice (slope 9) weights 3)=valD9 p.head := by
    rw [u]
    have q1 : p.head 1=1 := by rw [p.zero_weight 1 rfl,h.l,ground_one]
    have q4 : p.head 4=1 := by rw [p.zero_weight 4 rfl,h.f,ground_one]
    have q9 : p.head 9=1 := by rw [p.zero_weight 9 rfl,h.w,ground_one]
    have h31 : (31:ResidueField V.valuationSubring)=0 := by simpa using CharP.cast_eq_zero (ResidueField V.valuationSubring) 31
    norm_num [readPoly,upto,valD9,q1,q4,q9]
    linear_combination -(-2675*p.head 0*p.head 7-3344*p.head 2^3-6689*p.head 0*p.head 2-2229*p.head 0*p.head 3+5575*p.head 10+13379*p.head 2*p.head 12)*h31
  rw [t] at e
  exact e
#print axioms estimateD9

def valD10 {F : Type} [CommRing F] (y : Fin 13→F) : F :=
  14*y 0+26*y 2^2+10*y 5+8*y 2*y 7+20*y 12
#print axioms valD10
theorem estimateD10 (h : Base x) (p : Scaling V weights x) :
    Leads p 2 (readPoly x (slope 10)) (valD10 p.head) := by
  have e := p.lead (slope 10) 2 (by decide +kernel)
  have u : slice (slope 10) weights 2=[⟨12960,1,0,0,0,2,0,0,0,0,1,0,0,0⟩,
    ⟨88128,0,0,2,0,1,0,0,0,0,0,0,0,0⟩,
    ⟨24192,1,1,0,0,2,0,0,0,0,0,0,0,0⟩,
    ⟨-15552,0,0,0,0,1,1,0,0,0,0,0,0,0⟩,
    ⟨51840,0,0,1,0,0,0,0,1,0,0,0,0,0⟩,
    ⟨-138240,0,0,0,0,1,0,0,0,0,0,0,0,1⟩] := by decide +kernel
  have t : readPoly p.head (slice (slope 10) weights 2)=valD10 p.head := by
    rw [u]
    have q1 : p.head 1=1 := by rw [p.zero_weight 1 rfl,h.l,ground_one]
    have q4 : p.head 4=1 := by rw [p.zero_weight 4 rfl,h.f,ground_one]
    have q9 : p.head 9=1 := by rw [p.zero_weight 9 rfl,h.w,ground_one]
    have h31 : (31:ResidueField V.valuationSubring)=0 := by simpa using CharP.cast_eq_zero (ResidueField V.valuationSubring) 31
    norm_num [readPoly,upto,valD10,q1,q4,q9]
    linear_combination -(-1198*p.head 0-2842*p.head 2^2+502*p.head 5-1672*p.head 2*p.head 7+4460*p.head 12)*h31
  rw [t] at e
  exact e
#print axioms estimateD10


end FCorner
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.Balanced (Term Codes evalTerms termEval decode key_prod)
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 65000

open IsLocalRing
open MultiplicationBudget.BReflection.Balanced (ground ground_lift ground_small)

open Endpoints
namespace FCorner

open MultiplicationBudget.BReflection.Balanced (ground_one)
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {V : Valuation K Γ} {x : Fin 13→K} [CharP (ResidueField V.valuationSubring) 31]
def valC4 {F : Type} [CommRing F] (y : Fin 13→F) : F :=
  26*y 2^3+26*y 0*y 2+13*y 0*y 3+20*y 10+1*y 7*y 12
#print axioms valC4
theorem estimateC4 (h : Base x) (p : Scaling V weights x) :
    Leads p 3 (readPoly x (fixed 4)) (valC4 p.head) := by
  have l : TCorner.low (fixed 4) weights 3=[⟨480,0,0,0,0,3,0,0,0,0,1,0,0,0⟩,
    ⟨-480,0,1,0,0,3,0,0,0,0,0,0,0,0⟩] := by decide +kernel
  have z : readPoly x (TCorner.low (fixed 4) weights 3)=0 := by
    rw [l]
    simp only [readPoly,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,upto]
    rw [h.l,h.f,h.w]
    ring
  have e := read_initial p z
  have u : slice (fixed 4) weights 3=[⟨34560,0,0,3,0,1,0,0,0,0,0,0,0,0⟩,
    ⟨34560,1,1,1,0,2,0,0,0,0,0,0,0,0⟩,
    ⟨17280,1,1,0,1,2,0,0,0,0,0,0,0,0⟩,
    ⟨-19200,0,1,0,0,3,0,0,0,0,0,1,0,0⟩,
    ⟨207360,0,0,0,0,0,0,0,1,0,0,0,0,1⟩] := by decide +kernel
  have t : readPoly p.head (slice (fixed 4) weights 3)=valC4 p.head := by
    rw [u]
    have q1 : p.head 1=1 := by rw [p.zero_weight 1 rfl,h.l,ground_one]
    have q4 : p.head 4=1 := by rw [p.zero_weight 4 rfl,h.f,ground_one]
    have h31 : (31:ResidueField V.valuationSubring)=0 := by simpa using CharP.cast_eq_zero (ResidueField V.valuationSubring) 31
    norm_num [readPoly,upto,valC4,q1,q4]
    linear_combination -(-1114*p.head 2^3-1114*p.head 0*p.head 2-557*p.head 0*p.head 3+620*p.head 10-6689*p.head 7*p.head 12)*h31
  rw [t] at e
  exact e
#print axioms estimateC4

def valC5 {F : Type} [CommRing F] (y : Fin 13→F) : F :=
  20*y 2+5*y 7
#print axioms valC5
theorem estimateC5 (h : Base x) (p : Scaling V weights x) :
    Leads p 1 (readPoly x (fixed 5)) (valC5 p.head) := by
  have e := p.lead (fixed 5) 1 (by decide +kernel)
  have u : slice (fixed 5) weights 1=[⟨-19200,0,1,1,0,3,0,0,0,0,0,0,0,0⟩,
    ⟨-34560,0,1,0,0,2,0,0,1,0,0,0,0,0⟩] := by decide +kernel
  have t : readPoly p.head (slice (fixed 5) weights 1)=valC5 p.head := by
    rw [u]
    have q1 : p.head 1=1 := by rw [p.zero_weight 1 rfl,h.l,ground_one]
    have q4 : p.head 4=1 := by rw [p.zero_weight 4 rfl,h.f,ground_one]
    have h31 : (31:ResidueField V.valuationSubring)=0 := by simpa using CharP.cast_eq_zero (ResidueField V.valuationSubring) 31
    norm_num [readPoly,upto,valC5,q1,q4]
    linear_combination -(620*p.head 2+1115*p.head 7)*h31
  rw [t] at e
  exact e
#print axioms estimateC5

def valC6 {F : Type} [CommRing F] (y : Fin 13→F) : F :=
  13*y 2^2+27*y 0+3*y 7^2+5*y 12
#print axioms valC6
theorem estimateC6 (h : Base x) (p : Scaling V weights x) :
    Leads p 2 (readPoly x (fixed 6)) (valC6 p.head) := by
  have e := p.lead (fixed 6) 2 (by decide +kernel)
  have u : slice (fixed 6) weights 2=[⟨4320,0,0,2,0,2,0,0,0,0,1,0,0,0⟩,
    ⟨960,1,1,0,0,3,0,0,0,0,1,0,0,0⟩,
    ⟨4320,0,0,0,0,2,1,0,0,0,1,0,0,0⟩,
    ⟨-12960,0,0,0,0,0,0,0,2,0,1,0,0,0⟩,
    ⟨12960,0,1,2,0,2,0,0,0,0,0,0,0,0⟩,
    ⟨2880,1,2,0,0,3,0,0,0,0,0,0,0,0⟩,
    ⟨-4320,0,1,0,0,2,1,0,0,0,0,0,0,0⟩,
    ⟨-7776,0,1,0,0,0,0,0,2,0,0,0,0,0⟩,
    ⟨-34560,0,1,0,0,2,0,0,0,0,0,0,0,1⟩] := by decide +kernel
  have t : readPoly p.head (slice (fixed 6) weights 2)=valC6 p.head := by
    rw [u]
    have q1 : p.head 1=1 := by rw [p.zero_weight 1 rfl,h.l,ground_one]
    have q4 : p.head 4=1 := by rw [p.zero_weight 4 rfl,h.f,ground_one]
    have q9 : p.head 9=1 := by rw [p.zero_weight 9 rfl,h.w,ground_one]
    have h31 : (31:ResidueField V.valuationSubring)=0 := by simpa using CharP.cast_eq_zero (ResidueField V.valuationSubring) 31
    norm_num [readPoly,upto,valC6,q1,q4,q9]
    linear_combination -(-557*p.head 2^2-123*p.head 0+669*p.head 7^2+1115*p.head 12)*h31
  rw [t] at e
  exact e
#print axioms estimateC6

def valC8 {F : Type} [CommRing F] (y : Fin 13→F) : F :=
  24*y 2^2+13*y 0+15*y 5+15*y 2*y 7+15*y 7^2
#print axioms valC8
theorem estimateC8 (h : Base x) (p : Scaling V weights x) :
    Leads p 2 (readPoly x (fixed 8)) (valC8 p.head) := by
  have e := p.lead (fixed 8) 2 (by decide +kernel)
  have u : slice (fixed 8) weights 2=[⟨-23040,0,1,2,0,3,0,0,0,0,0,0,0,0⟩,
    ⟨-2560,1,2,0,0,4,0,0,0,0,0,0,0,0⟩,
    ⟨15360,0,1,0,0,3,1,0,0,0,0,0,0,0⟩,
    ⟨-103680,0,1,1,0,2,0,0,1,0,0,0,0,0⟩,
    ⟨-103680,0,1,0,0,1,0,0,2,0,0,0,0,0⟩] := by decide +kernel
  have t : readPoly p.head (slice (fixed 8) weights 2)=valC8 p.head := by
    rw [u]
    have q1 : p.head 1=1 := by rw [p.zero_weight 1 rfl,h.l,ground_one]
    have q4 : p.head 4=1 := by rw [p.zero_weight 4 rfl,h.f,ground_one]
    have h31 : (31:ResidueField V.valuationSubring)=0 := by simpa using CharP.cast_eq_zero (ResidueField V.valuationSubring) 31
    norm_num [readPoly,upto,valC8,q1,q4]
    linear_combination -(744*p.head 2^2+83*p.head 0-495*p.head 5+3345*p.head 2*p.head 7+3345*p.head 7^2)*h31
  rw [t] at e
  exact e
#print axioms estimateC8

def valC9 {F : Type} [CommRing F] (y : Fin 13→F) : F :=
  8*y 2^3+19*y 0*y 2+16*y 2^2*y 7+25*y 2*y 7^2+2*y 0*y 3+14*y 10+28*y 0*y 7+15*y 2*y 12+20*y 7*y 12
#print axioms valC9
theorem estimateC9 (h : Base x) (p : Scaling V weights x) :
    Leads p 3 (readPoly x (fixed 9)) (valC9 p.head) := by
  have l : TCorner.low (fixed 9) weights 3=[⟨-160,0,1,0,0,4,0,0,0,0,1,0,0,0⟩,
    ⟨160,0,2,0,0,4,0,0,0,0,0,0,0,0⟩] := by decide +kernel
  have z : readPoly x (TCorner.low (fixed 9) weights 3)=0 := by
    rw [l]
    simp only [readPoly,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,upto]
    rw [h.l,h.f,h.w]
    ring
  have e := read_initial p z
  have u : slice (fixed 9) weights 3=[⟨5760,0,0,3,0,2,0,0,0,0,1,0,0,0⟩,
    ⟨5280,1,1,1,0,3,0,0,0,0,1,0,0,0⟩,
    ⟨25920,0,0,1,0,2,1,0,0,0,1,0,0,0⟩,
    ⟨25920,0,0,2,0,1,0,0,1,0,1,0,0,0⟩,
    ⟨25920,0,0,0,0,1,1,0,1,0,1,0,0,0⟩,
    ⟨25920,0,0,1,0,0,0,0,2,0,1,0,0,0⟩,
    ⟨46080,0,1,3,0,2,0,0,0,0,0,0,0,0⟩,
    ⟨6240,1,2,1,0,3,0,0,0,0,0,0,0,0⟩,
    ⟨-1920,1,2,0,1,3,0,0,0,0,0,0,0,0⟩,
    ⟨6400,0,2,0,0,4,0,0,0,0,0,1,0,0⟩,
    ⟨-25920,0,1,1,0,2,1,0,0,0,0,0,0,0⟩,
    ⟨77760,0,1,2,0,1,0,0,1,0,0,0,0,0⟩,
    ⟨20736,1,2,0,0,2,0,0,1,0,0,0,0,0⟩,
    ⟨-25920,0,1,0,0,1,1,0,1,0,0,0,0,0⟩,
    ⟨15552,0,1,1,0,0,0,0,2,0,0,0,0,0⟩,
    ⟨-103680,0,1,1,0,2,0,0,0,0,0,0,0,1⟩,
    ⟨-138240,0,1,0,0,1,0,0,1,0,0,0,0,1⟩] := by decide +kernel
  have t : readPoly p.head (slice (fixed 9) weights 3)=valC9 p.head := by
    rw [u]
    have q1 : p.head 1=1 := by rw [p.zero_weight 1 rfl,h.l,ground_one]
    have q4 : p.head 4=1 := by rw [p.zero_weight 4 rfl,h.f,ground_one]
    have q9 : p.head 9=1 := by rw [p.zero_weight 9 rfl,h.w,ground_one]
    have h31 : (31:ResidueField V.valuationSubring)=0 := by simpa using CharP.cast_eq_zero (ResidueField V.valuationSubring) 31
    norm_num [readPoly,upto,valC9,q1,q4,q9]
    linear_combination -(-1672*p.head 2^3-371*p.head 0*p.head 2-3344*p.head 2^2*p.head 7-1337*p.head 2*p.head 7^2+62*p.head 0*p.head 3-206*p.head 10-668*p.head 0*p.head 7+3345*p.head 2*p.head 12+4460*p.head 7*p.head 12)*h31
  rw [t] at e
  exact e
#print axioms estimateC9

def valC10 {F : Type} [CommRing F] (y : Fin 13→F) : F :=
  2*y 2^2+16*y 0+2*y 2*y 7+3*y 7^2+5*y 5+27*y 12
#print axioms valC10
theorem estimateC10 (h : Base x) (p : Scaling V weights x) :
    Leads p 2 (readPoly x (fixed 10)) (valC10 p.head) := by
  have e := p.lead (fixed 10) 2 (by decide +kernel)
  have u : slice (fixed 10) weights 2=[⟨4320,0,0,2,0,3,0,0,0,0,1,0,0,0⟩,
    ⟨-480,1,1,0,0,4,0,0,0,0,1,0,0,0⟩,
    ⟨12960,0,0,1,0,2,0,0,1,0,1,0,0,0⟩,
    ⟨8640,0,0,0,0,1,0,0,2,0,1,0,0,0⟩,
    ⟨-288,0,1,2,0,3,0,0,0,0,0,0,0,0⟩,
    ⟨-992,1,2,0,0,4,0,0,0,0,0,0,0,0⟩,
    ⟨1152,0,1,0,0,3,1,0,0,0,0,0,0,0⟩,
    ⟨-2592,0,1,0,0,1,0,0,2,0,0,0,0,0⟩,
    ⟨3840,0,1,0,0,3,0,0,0,0,0,0,0,1⟩] := by decide +kernel
  have t : readPoly p.head (slice (fixed 10) weights 2)=valC10 p.head := by
    rw [u]
    have q1 : p.head 1=1 := by rw [p.zero_weight 1 rfl,h.l,ground_one]
    have q4 : p.head 4=1 := by rw [p.zero_weight 4 rfl,h.f,ground_one]
    have q9 : p.head 9=1 := by rw [p.zero_weight 9 rfl,h.w,ground_one]
    have h31 : (31:ResidueField V.valuationSubring)=0 := by simpa using CharP.cast_eq_zero (ResidueField V.valuationSubring) 31
    norm_num [readPoly,upto,valC10,q1,q4,q9]
    linear_combination -(-130*p.head 2^2+48*p.head 0-418*p.head 2*p.head 7-195*p.head 7^2-37*p.head 5-123*p.head 12)*h31
  rw [t] at e
  exact e
#print axioms estimateC10

def valL {F : Type} [CommRing F] (_y : Fin 13→F) : F :=
  26
#print axioms valL

theorem estimateL (p : Scaling V weights x) :
    Leads p 0 (readPoly x (shift true astL)) (valL p.head) := by
  have e := p.lead (shift true astL) 0 (by decide +kernel)
  have u : slice (shift true astL) weights 0=[⟨7776,0,0,0,0,0,0,0,0,0,0,0,0,0⟩] := by decide +kernel
  have t : readPoly p.head (slice (shift true astL) weights 0)=valL p.head := by
    rw [u]
    have h31 : (31:ResidueField V.valuationSubring)=0 := by simpa using CharP.cast_eq_zero (ResidueField V.valuationSubring) 31
    norm_num [readPoly,upto,valL]
    linear_combination -(-250)*h31
  rw [t] at e
  exact e
#print axioms estimateL

def valR {F : Type} [CommRing F] (_y : Fin 13→F) : F :=
  8
#print axioms valR

theorem estimateR (p : Scaling V weights x) :
    Leads p 0 (readPoly x (shift true astR)) (valR p.head) := by
  have e := p.lead (shift true astR) 0 (by decide +kernel)
  have u : slice (shift true astR) weights 0=[⟨-358318080,0,0,0,0,0,0,0,0,0,0,0,0,0⟩] := by decide +kernel
  have t : readPoly p.head (slice (shift true astR) weights 0)=valR p.head := by
    rw [u]
    have h31 : (31:ResidueField V.valuationSubring)=0 := by simpa using CharP.cast_eq_zero (ResidueField V.valuationSubring) 31
    norm_num [readPoly,upto,valR]
    linear_combination -(11558648)*h31
  rw [t] at e
  exact e
#print axioms estimateR

def valS {F : Type} [CommRing F] (y : Fin 13→F) : F :=
  20*y 2+5*y 3
#print axioms valS
theorem estimateS (p : Scaling V weights x) :
    Leads p 1 (readPoly x (shift true astS)) (valS p.head) := by
  have e := p.lead (shift true astS) 1 (by decide +kernel)
  have u : slice (shift true astS) weights 1=[⟨214990848,0,0,1,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨53747712,0,0,0,1,0,0,0,0,0,0,0,0,0⟩] := by decide +kernel
  have t : readPoly p.head (slice (shift true astS) weights 1)=valS p.head := by
    rw [u]
    have h31 : (31:ResidueField V.valuationSubring)=0 := by simpa using CharP.cast_eq_zero (ResidueField V.valuationSubring) 31
    norm_num [readPoly,upto,valS]
    linear_combination -(-6935188*p.head 2-1733797*p.head 3)*h31
  rw [t] at e
  exact e
#print axioms estimateS

def valX {F : Type} [CommRing F] (y : Fin 13→F) : F :=
  6*y 2+2*y 3
#print axioms valX
theorem estimateX (p : Scaling V weights x) :
    Leads p 1 (readPoly x (shift true astX)) (valX p.head) := by
  have e := p.lead (shift true astX) 1 (by decide +kernel)
  have u : slice (shift true astX) weights 1=[⟨-268738560,0,0,1,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨-89579520,0,0,0,1,0,0,0,0,0,0,0,0,0⟩] := by decide +kernel
  have t : readPoly p.head (slice (shift true astX) weights 1)=valX p.head := by
    rw [u]
    have h31 : (31:ResidueField V.valuationSubring)=0 := by simpa using CharP.cast_eq_zero (ResidueField V.valuationSubring) 31
    norm_num [readPoly,upto,valX]
    linear_combination -(8668986*p.head 2+2889662*p.head 3)*h31
  rw [t] at e
  exact e
#print axioms estimateX


end FCorner
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
