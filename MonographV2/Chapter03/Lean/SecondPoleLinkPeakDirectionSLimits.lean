import SecondPoleLinkPeakDirectionSElim
import SecondPoleLinkPeakDirectionCResolve
import SecondPoleLinkPeakDirectionShiftBounds
import SecondPoleLinkPeakDirectionXPair

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.Balanced (Term Codes evalTerms termEval decode key_prod)
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 65000

open IsLocalRing
open MultiplicationBudget.BReflection.Balanced (ground ground_lift ground_small)

open Endpoints
namespace SCorner

structure Principal {K : Type} [Field K] (x : Fin 13→K) : Prop where
  row0 : 18*x 0^5+29*x 0^3*x 2+30*x 0^3*x 3+3*x 0*x 2^2+3*x 0*x 2*x 3+16*x 0*x 3^2=0
  row4 : 14*x 0^2*x 3+26*x 12=0
  row5 : 18*x 4*x 5^2+28*x 0^6+15*x 0^4*x 2+14*x 0^2*x 2^2+21*x 2^3+16*x 0^3*x 4+16*x 0*x 2*x 4+6*x 4^2+26*x 8=0
  row6 : 13*x 0^5+2*x 0^3*x 2+28*x 0*x 2^2+28*x 0*x 2*x 3+23*x 10+18*x 0*x 12=0
  row7 : 1*x 0^3*x 5^2+23*x 0^6+7*x 0^4*x 2+22*x 0^2*x 2^2+2*x 0^3*x 4+14*x 4^2+28*x 0*x 2*x 5^2+14*x 0*x 3*x 5^2+11*x 4*x 5^2+24*x 2^3+17*x 0^4*x 3+9*x 0^2*x 2*x 3+20*x 0*x 2*x 4+30*x 0*x 3*x 4+16*x 0*x 10+28*x 8+5*x 5*x 11+10*x 2*x 12=0
  row8 : 23*x 5^2+18*x 4=0
  row9 : 2*x 0^3*x 5+19*x 4*x 5+25*x 5^3+25*x 0*x 2*x 5+28*x 0*x 3*x 5+18*x 11=0
  row10 : 1*x 0^3+28*x 0*x 2+21*x 4+1*x 5^2+14*x 0*x 3=0

open MultiplicationBudget.BReflection.Balanced (ground_one)
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {V : Valuation K Γ} {x : Fin 13→K} {b : K} [CharP (ResidueField V.valuationSubring) 31]

theorem Equations.read0 (e : Equations x b) (p : Scaling V weights x) :
    let y := p.head
    18*y 0^5+29*y 0^3*y 2+30*y 0^3*y 3+3*y 0*y 2^2+3*y 0*y 2*y 3+16*y 0*y 3^2=0 := by
  have h := e.origin
  have a := p.read (raw false 0) 10 (by decide +kernel) h
  have r : slice (raw false 0) weights 10=[⟨-62208,5,1,0,0,0,0,0,0,0,1,0,0,0⟩,
    ⟨622080,3,0,1,0,0,0,0,0,0,1,0,0,0⟩,
    ⟨311040,3,0,0,1,0,0,0,0,0,1,0,0,0⟩,
    ⟨-62208,5,2,0,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨-1036800,3,1,1,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨622080,1,0,2,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨-518400,3,1,0,1,0,0,0,0,0,0,0,0,0⟩,
    ⟨622080,1,0,1,1,0,0,0,0,0,0,0,0,0⟩,
    ⟨103680,1,0,0,2,0,0,0,0,0,0,0,0,0⟩] := by decide +kernel
  rw [r] at a
  intro y
  have h1 : y 1=1 := by rw [show y=p.head from rfl,p.zero_weight 1 rfl,e.l,ground_one]
  have h9 : y 9=1 := by rw [show y=p.head from rfl,p.zero_weight 9 rfl,e.w,ground_one]
  change readPoly y _=0 at a
  norm_num [readPoly,upto,h1,h9] at a
  have h31 : (31:ResidueField V.valuationSubring)=0 := by simpa using CharP.cast_eq_zero (ResidueField V.valuationSubring) 31
  linear_combination a+(4014*y 0^5+13379*y 0^3*y 2+6690*y 0^3*y 3-20067*y 0*y 2^2-20067*y 0*y 2*y 3-3344*y 0*y 3^2)*h31

#print axioms Equations.read0

theorem Equations.read4 (e : Equations x b) (p : Scaling V weights x) :
    let y := p.head
    14*y 0^2*y 3+26*y 12=0 := by
  have h := e.rows 4 (by decide)
  have a := p.read (raw false 4) 8 (by decide +kernel) h
  have r : slice (raw false 4) weights 8=[⟨-622080,2,1,0,1,0,0,0,1,0,0,0,0,0⟩,
    ⟨311040,2,0,0,1,0,0,0,0,0,0,0,0,0⟩,
    ⟨248832,0,0,0,0,0,0,0,1,0,0,0,0,1⟩] := by decide +kernel
  rw [r] at a
  intro y
  have h1 : y 1=1 := by rw [show y=p.head from rfl,p.zero_weight 1 rfl,e.l,ground_one]
  have h7 : y 7=1 := by rw [show y=p.head from rfl,p.zero_weight 7 rfl,e.s,ground_one]
  change readPoly y _=0 at a
  norm_num [readPoly,upto,h1,h7] at a
  have h31 : (31:ResidueField V.valuationSubring)=0 := by simpa using CharP.cast_eq_zero (ResidueField V.valuationSubring) 31
  linear_combination a+(10034*y 0^2*y 3-8026*y 12)*h31

#print axioms Equations.read4

theorem Equations.read5 (e : Equations x b) (p : Scaling V weights x) :
    let y := p.head
    18*y 4*y 5^2+28*y 0^6+15*y 0^4*y 2+14*y 0^2*y 2^2+21*y 2^3+16*y 0^3*y 4+16*y 0*y 2*y 4+6*y 4^2+26*y 8=0 := by
  have h := e.rows 5 (by decide)
  have low : TCorner.low (raw false 5) weights 12=[⟨-373248,1,1,0,0,0,0,0,2,0,0,0,0,0⟩,
    ⟨373248,1,0,0,0,0,0,0,1,0,0,0,0,0⟩] := by decide +kernel
  have z : readPoly x (TCorner.low (raw false 5) weights 12)=0 := by
    rw [low]
    simp only [readPoly,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,upto]
    rw [e.l,e.s,e.w]
    ring
  rw [TCorner.read_partition _ _ weights 12,z,zero_add] at h
  have a := p.read (TCorner.high (raw false 5) weights 12) 12 (by decide +kernel) h
  have r : slice (TCorner.high (raw false 5) weights 12) weights 12=[⟨-124416,0,0,0,0,1,2,0,0,0,0,0,0,0⟩,
    ⟨663552,6,3,0,0,0,0,0,1,0,0,0,0,0⟩,
    ⟨-8460288,4,2,1,0,0,0,0,1,0,0,0,0,0⟩,
    ⟨-2239488,2,1,2,0,0,0,0,1,0,0,0,0,0⟩,
    ⟨497664,0,0,3,0,0,0,0,1,0,0,0,0,0⟩,
    ⟨746496,3,2,0,0,1,0,0,1,0,0,0,0,0⟩,
    ⟨746496,1,1,1,0,1,0,0,1,0,0,0,0,0⟩,
    ⟨-41472,0,1,0,0,2,0,0,1,0,0,0,0,0⟩,
    ⟨248832,0,0,0,0,0,0,0,1,1,0,0,0,0⟩] := by decide +kernel
  rw [r] at a
  intro y
  have h1 : y 1=1 := by rw [show y=p.head from rfl,p.zero_weight 1 rfl,e.l,ground_one]
  have h7 : y 7=1 := by rw [show y=p.head from rfl,p.zero_weight 7 rfl,e.s,ground_one]
  change readPoly y _=0 at a
  norm_num [readPoly,upto,h1,h7] at a
  have h31 : (31:ResidueField V.valuationSubring)=0 := by simpa using CharP.cast_eq_zero (ResidueField V.valuationSubring) 31
  linear_combination a+(4014*y 4*y 5^2-21404*y 0^6+272913*y 0^4*y 2+72242*y 0^2*y 2^2-16053*y 2^3-24080*y 0^3*y 4-24080*y 0*y 2*y 4+1338*y 4^2-8026*y 8)*h31

#print axioms Equations.read5

theorem Equations.read6 (e : Equations x b) (p : Scaling V weights x) :
    let y := p.head
    13*y 0^5+2*y 0^3*y 2+28*y 0*y 2^2+28*y 0*y 2*y 3+23*y 10+18*y 0*y 12=0 := by
  have h := e.rows 6 (by decide)
  have low : TCorner.low (raw false 6) weights 10=[⟨-15552,0,0,0,0,0,0,0,2,0,1,0,0,0⟩,
    ⟨15552,0,1,0,0,0,0,0,2,0,0,0,0,0⟩] := by decide +kernel
  have z : readPoly x (TCorner.low (raw false 6) weights 10)=0 := by
    rw [low]
    simp only [readPoly,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,upto]
    rw [e.l,e.s,e.w]
    ring
  rw [TCorner.read_partition _ _ weights 10,z,zero_add] at h
  have a := p.read (TCorner.high (raw false 6) weights 10) 10 (by decide +kernel) h
  have r : slice (TCorner.high (raw false 6) weights 10) weights 10=[⟨62208,5,2,0,0,0,0,0,1,0,1,0,0,0⟩,
    ⟨-622080,3,1,1,0,0,0,0,1,0,1,0,0,0⟩,
    ⟨62208,5,3,0,0,0,0,0,1,0,0,0,0,0⟩,
    ⟨1036800,3,2,1,0,0,0,0,1,0,0,0,0,0⟩,
    ⟨-622080,1,1,2,0,0,0,0,1,0,0,0,0,0⟩,
    ⟨622080,3,2,0,1,0,0,0,1,0,0,0,0,0⟩,
    ⟨-622080,1,1,1,1,0,0,0,1,0,0,0,0,0⟩,
    ⟨-373248,0,1,0,0,0,0,0,2,0,0,1,0,0⟩,
    ⟨-622080,3,1,0,1,0,0,0,0,0,0,0,0,0⟩,
    ⟨-497664,1,1,0,0,0,0,0,1,0,0,0,0,1⟩,
    ⟨373248,1,0,0,0,0,0,0,0,0,0,0,0,1⟩] := by decide +kernel
  rw [r] at a
  intro y
  have h1 : y 1=1 := by rw [show y=p.head from rfl,p.zero_weight 1 rfl,e.l,ground_one]
  have h7 : y 7=1 := by rw [show y=p.head from rfl,p.zero_weight 7 rfl,e.s,ground_one]
  have h9 : y 9=1 := by rw [show y=p.head from rfl,p.zero_weight 9 rfl,e.w,ground_one]
  change readPoly y _=0 at a
  norm_num [readPoly,upto,h1,h7,h9] at a
  have h31 : (31:ResidueField V.valuationSubring)=0 := by simpa using CharP.cast_eq_zero (ResidueField V.valuationSubring) 31
  linear_combination a+(-4013*y 0^5-13378*y 0^3*y 2+20068*y 0*y 2^2+20068*y 0*y 2*y 3+12041*y 10+4014*y 0*y 12)*h31

#print axioms Equations.read6

theorem Equations.read7 (e : Equations x b) (p : Scaling V weights x) :
    let y := p.head
    1*y 0^3*y 5^2+23*y 0^6+7*y 0^4*y 2+22*y 0^2*y 2^2+2*y 0^3*y 4+14*y 4^2+28*y 0*y 2*y 5^2+14*y 0*y 3*y 5^2+11*y 4*y 5^2+24*y 2^3+17*y 0^4*y 3+9*y 0^2*y 2*y 3+20*y 0*y 2*y 4+30*y 0*y 3*y 4+16*y 0*y 10+28*y 8+5*y 5*y 11+10*y 2*y 12=0 := by
  have h := e.rows 7 (by decide)
  have low : TCorner.low (raw false 7) weights 12=[⟨31104,1,0,0,0,0,0,0,2,0,1,0,0,0⟩,
    ⟨-62208,1,1,0,0,0,0,0,2,0,0,0,0,0⟩,
    ⟨31104,1,0,0,0,0,0,0,1,0,0,0,0,0⟩] := by decide +kernel
  have z : readPoly x (TCorner.low (raw false 7) weights 12)=0 := by
    rw [low]
    simp only [readPoly,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,upto]
    rw [e.l,e.s,e.w]
    ring
  rw [TCorner.read_partition _ _ weights 12,z,zero_add] at h
  have a := p.read (TCorner.high (raw false 7) weights 12) 12 (by decide +kernel) h
  have r : slice (TCorner.high (raw false 7) weights 12) weights 12=[⟨-311040,3,0,0,0,0,2,0,0,0,1,0,0,0⟩,
    ⟨-31104,6,2,0,0,0,0,0,1,0,1,0,0,0⟩,
    ⟨2799360,4,1,1,0,0,0,0,1,0,1,0,0,0⟩,
    ⟨-933120,2,0,2,0,0,0,0,1,0,1,0,0,0⟩,
    ⟨-207360,3,1,0,0,1,0,0,1,0,1,0,0,0⟩,
    ⟨5184,0,0,0,0,2,0,0,1,0,1,0,0,0⟩,
    ⟨93312,6,1,0,0,0,0,0,0,0,1,0,0,0⟩,
    ⟨-933120,4,0,1,0,0,0,0,0,0,1,0,0,0⟩,
    ⟨518400,3,1,0,0,0,2,0,0,0,0,0,0,0⟩,
    ⟨-622080,1,0,1,0,0,2,0,0,0,0,0,0,0⟩,
    ⟨-311040,1,0,0,1,0,2,0,0,0,0,0,0,0⟩,
    ⟨31104,0,0,0,0,1,2,0,0,0,0,0,0,0⟩,
    ⟨-314496,6,3,0,0,0,0,0,1,0,0,0,0,0⟩,
    ⟨-4541184,4,2,1,0,0,0,0,1,0,0,0,0,0⟩,
    ⟨3856896,2,1,2,0,0,0,0,1,0,0,0,0,0⟩,
    ⟨-165888,0,0,3,0,0,0,0,1,0,0,0,0,0⟩,
    ⟨-622080,4,2,0,1,0,0,0,1,0,0,0,0,0⟩,
    ⟨2488320,2,1,1,1,0,0,0,1,0,0,0,0,0⟩,
    ⟨407808,3,2,0,0,1,0,0,1,0,0,0,0,0⟩,
    ⟨-352512,1,1,1,0,1,0,0,1,0,0,0,0,0⟩,
    ⟨-207360,1,1,0,1,1,0,0,1,0,0,0,0,0⟩,
    ⟨5184,0,1,0,0,2,0,0,1,0,0,0,0,0⟩,
    ⟨1492992,1,1,0,0,0,0,0,2,0,0,1,0,0⟩,
    ⟨93312,6,2,0,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨1555200,4,1,1,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨-933120,2,0,2,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨933120,4,1,0,1,0,0,0,0,0,0,0,0,0⟩,
    ⟨-622080,2,0,1,1,0,0,0,0,0,0,0,0,0⟩,
    ⟨20736,0,0,0,0,0,0,0,1,1,0,0,0,0⟩,
    ⟨-746496,1,0,0,0,0,0,0,1,0,0,1,0,0⟩,
    ⟨-248832,0,0,0,0,0,1,0,1,0,0,0,1,0⟩,
    ⟨746496,2,1,0,0,0,0,0,1,0,0,0,0,1⟩,
    ⟨-497664,0,0,1,0,0,0,0,1,0,0,0,0,1⟩,
    ⟨-746496,2,0,0,0,0,0,0,0,0,0,0,0,1⟩] := by decide +kernel
  rw [r] at a
  intro y
  have h1 : y 1=1 := by rw [show y=p.head from rfl,p.zero_weight 1 rfl,e.l,ground_one]
  have h7 : y 7=1 := by rw [show y=p.head from rfl,p.zero_weight 7 rfl,e.s,ground_one]
  have h9 : y 9=1 := by rw [show y=p.head from rfl,p.zero_weight 9 rfl,e.w,ground_one]
  change readPoly y _=0 at a
  norm_num [readPoly,upto,h1,h7,h9] at a
  have h31 : (31:ResidueField V.valuationSubring)=0 := by simpa using CharP.cast_eq_zero (ResidueField V.valuationSubring) 31
  linear_combination a+(-6689*y 0^3*y 5^2+5129*y 0^6+36121*y 0^4*y 2-64214*y 0^2*y 2^2-6466*y 0^3*y 4-334*y 4^2+20068*y 0*y 2*y 5^2+10034*y 0*y 3*y 5^2-1003*y 4*y 5^2+5352*y 2^3-10033*y 0^4*y 3-60201*y 0^2*y 2*y 3+11372*y 0*y 2*y 4+6690*y 0*y 3*y 4-24080*y 0*y 10-668*y 8+8027*y 5*y 11+16054*y 2*y 12)*h31

#print axioms Equations.read7

theorem Equations.read8 (e : Equations x b) (p : Scaling V weights x) :
    let y := p.head
    23*y 5^2+18*y 4=0 := by
  have h := e.rows 8 (by decide)
  have a := p.read (raw false 8) 6 (by decide +kernel) h
  have r : slice (raw false 8) weights 6=[⟨-373248,0,0,0,0,0,2,0,1,0,0,0,0,0⟩,
    ⟨373248,3,2,0,0,0,0,0,2,0,0,0,0,0⟩,
    ⟨746496,1,1,1,0,0,0,0,2,0,0,0,0,0⟩,
    ⟨-124416,0,1,0,0,1,0,0,2,0,0,0,0,0⟩,
    ⟨-373248,3,1,0,0,0,0,0,1,0,0,0,0,0⟩,
    ⟨-746496,1,0,1,0,0,0,0,1,0,0,0,0,0⟩] := by decide +kernel
  rw [r] at a
  intro y
  have h1 : y 1=1 := by rw [show y=p.head from rfl,p.zero_weight 1 rfl,e.l,ground_one]
  have h7 : y 7=1 := by rw [show y=p.head from rfl,p.zero_weight 7 rfl,e.s,ground_one]
  change readPoly y _=0 at a
  norm_num [readPoly,upto,h1,h7] at a
  have h31 : (31:ResidueField V.valuationSubring)=0 := by simpa using CharP.cast_eq_zero (ResidueField V.valuationSubring) 31
  linear_combination a+(12041*y 5^2+4014*y 4)*h31

#print axioms Equations.read8

theorem Equations.read9 (e : Equations x b) (p : Scaling V weights x) :
    let y := p.head
    2*y 0^3*y 5+19*y 4*y 5+25*y 5^3+25*y 0*y 2*y 5+28*y 0*y 3*y 5+18*y 11=0 := by
  have h := e.rows 9 (by decide)
  have low : TCorner.low (raw false 9) weights 9=[⟨-139968,2,1,0,0,0,0,0,2,0,1,0,0,0⟩,
    ⟨31104,0,0,1,0,0,0,0,2,0,1,0,0,0⟩,
    ⟨93312,2,0,0,0,0,0,0,1,0,1,0,0,0⟩,
    ⟨139968,2,2,0,0,0,0,0,2,0,0,0,0,0⟩,
    ⟨-31104,0,1,1,0,0,0,0,2,0,0,0,0,0⟩,
    ⟨-93312,2,1,0,0,0,0,0,1,0,0,0,0,0⟩] := by decide +kernel
  have z : readPoly x (TCorner.low (raw false 9) weights 9)=0 := by
    rw [low]
    simp only [readPoly,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,upto]
    rw [e.l,e.s,e.w]
    ring
  rw [TCorner.read_partition _ _ weights 9,z,zero_add] at h
  have a := p.read (TCorner.high (raw false 9) weights 9) 9 (by decide +kernel) h
  have r : slice (TCorner.high (raw false 9) weights 9) weights 9=[⟨-622080,3,1,0,0,0,1,0,1,0,1,0,0,0⟩,
    ⟨31104,0,0,0,0,1,1,0,1,0,1,0,0,0⟩,
    ⟨41472,0,0,0,0,0,3,0,0,0,0,0,0,0⟩,
    ⟨1036800,3,2,0,0,0,1,0,1,0,0,0,0,0⟩,
    ⟨-1244160,1,1,1,0,0,1,0,1,0,0,0,0,0⟩,
    ⟨-622080,1,1,0,1,0,1,0,1,0,0,0,0,0⟩,
    ⟨51840,0,1,0,0,1,1,0,1,0,0,0,0,0⟩,
    ⟨-124416,0,1,0,0,0,0,0,2,0,0,0,1,0⟩] := by decide +kernel
  rw [r] at a
  intro y
  have h1 : y 1=1 := by rw [show y=p.head from rfl,p.zero_weight 1 rfl,e.l,ground_one]
  have h7 : y 7=1 := by rw [show y=p.head from rfl,p.zero_weight 7 rfl,e.s,ground_one]
  have h9 : y 9=1 := by rw [show y=p.head from rfl,p.zero_weight 9 rfl,e.w,ground_one]
  change readPoly y _=0 at a
  norm_num [readPoly,upto,h1,h7,h9] at a
  have h31 : (31:ResidueField V.valuationSubring)=0 := by simpa using CharP.cast_eq_zero (ResidueField V.valuationSubring) 31
  linear_combination a+(-13378*y 0^3*y 5-2675*y 4*y 5-1337*y 5^3+40135*y 0*y 2*y 5+20068*y 0*y 3*y 5+4014*y 11)*h31

#print axioms Equations.read9

theorem Equations.read10 (e : Equations x b) (p : Scaling V weights x) :
    let y := p.head
    1*y 0^3+28*y 0*y 2+21*y 4+1*y 5^2+14*y 0*y 3=0 := by
  have h := e.rows 10 (by decide)
  have a := p.read (raw false 10) 6 (by decide +kernel) h
  have r : slice (raw false 10) weights 6=[⟨-25920,3,1,0,0,0,0,0,2,0,1,0,0,0⟩,
    ⟨-155520,1,0,1,0,0,0,0,2,0,1,0,0,0⟩,
    ⟨10368,0,0,0,0,1,0,0,2,0,1,0,0,0⟩,
    ⟨-233280,3,0,0,0,0,0,0,1,0,1,0,0,0⟩,
    ⟨46656,0,0,0,0,0,2,0,1,0,0,0,0,0⟩,
    ⟨311040,3,2,0,0,0,0,0,2,0,0,0,0,0⟩,
    ⟨-311040,1,1,1,0,0,0,0,2,0,0,0,0,0⟩,
    ⟨-311040,1,1,0,1,0,0,0,2,0,0,0,0,0⟩,
    ⟨5184,0,1,0,0,1,0,0,2,0,0,0,0,0⟩,
    ⟨155520,3,1,0,0,0,0,0,1,0,0,0,0,0⟩,
    ⟨-155520,1,0,1,0,0,0,0,1,0,0,0,0,0⟩] := by decide +kernel
  rw [r] at a
  intro y
  have h1 : y 1=1 := by rw [show y=p.head from rfl,p.zero_weight 1 rfl,e.l,ground_one]
  have h7 : y 7=1 := by rw [show y=p.head from rfl,p.zero_weight 7 rfl,e.s,ground_one]
  have h9 : y 9=1 := by rw [show y=p.head from rfl,p.zero_weight 9 rfl,e.w,ground_one]
  change readPoly y _=0 at a
  norm_num [readPoly,upto,h1,h7,h9] at a
  have h31 : (31:ResidueField V.valuationSubring)=0 := by simpa using CharP.cast_eq_zero (ResidueField V.valuationSubring) 31
  linear_combination a+(-6689*y 0^3+20068*y 0*y 2-501*y 4-1505*y 5^2+10034*y 0*y 3)*h31

#print axioms Equations.read10


theorem Equations.principal (e : Equations x b) (p : Scaling V weights x) :
    Principal p.head :=
  ⟨e.read0 p,e.read4 p,e.read5 p,e.read6 p,e.read7 p,e.read8 p,e.read9 p,e.read10 p⟩

#print axioms Equations.principal
end SCorner
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31


/- The three extra initial equations needed at s=1. Neither u nor its
valuation occurs in these tests. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.Balanced (Term Codes evalTerms termEval decode key_prod)
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 65000

open IsLocalRing
open MultiplicationBudget.BReflection.Balanced (ground ground_lift ground_small)

open Endpoints
namespace SCorner

structure Extra {K : Type} [Field K] (x : Fin 13→K) : Prop where
  pair : x 3*x 11=0
  last : x 0=0 → x 3=0 → (-6912*x 4^2+103680*x 2^3)*x 4=0
  first : x 0=0 → x 2=0 → x 3=0

section
variable {K : Type} [Field K]
theorem lowH (y : Fin 13→K)
 :
    readPoly y (slice polH weights 4)= -62208*y 3 := by
  have q : slice polH weights 4=[⟨-62208,0,0,0,1,0,0,0,0,0,0,0,0,0⟩] := by decide +kernel
  rw [q]
  norm_num [readPoly,upto]
#print axioms lowH

theorem lowB (y : Fin 13→K)
 :
    readPoly y (slice polB weights 4)= -12960*y 3 := by
  have q : slice polB weights 4=[⟨-12960,0,0,0,1,0,0,0,0,0,0,0,0,0⟩] := by decide +kernel
  rw [q]
  norm_num [readPoly,upto]
#print axioms lowB

theorem lowU (y : Fin 13→K)
    (a : y 0=0) (b : y 2=0) :
    readPoly y (slice polU weights 8)= 51840*y 3^2 := by
  have q : slice polU weights 8=[⟨-62208,4,0,0,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨-207360,2,0,1,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨-103680,2,0,0,1,0,0,0,0,0,0,0,0,0⟩,
    ⟨311040,0,0,2,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨311040,0,0,1,1,0,0,0,0,0,0,0,0,0⟩,
    ⟨51840,0,0,0,2,0,0,0,0,0,0,0,0,0⟩] := by decide +kernel
  rw [q]
  norm_num [readPoly,upto,a,b]
#print axioms lowU

theorem lowY (y : Fin 13→K)
    (a : y 0=0) (b : y 3=0) :
    readPoly y (slice polY weights 12)= -6912*y 4^2+103680*y 2^3 := by
  have q : slice polY weights 12=[⟨200448,6,0,0,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨518400,4,0,1,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨-1555200,2,0,2,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨259200,4,0,0,1,0,0,0,0,0,0,0,0,0⟩,
    ⟨-1555200,2,0,1,1,0,0,0,0,0,0,0,0,0⟩,
    ⟨-259200,2,0,0,2,0,0,0,0,0,0,0,0,0⟩,
    ⟨-69120,3,0,0,0,1,0,0,0,0,0,0,0,0⟩,
    ⟨-6912,0,0,0,0,2,0,0,0,0,0,0,0,0⟩,
    ⟨103680,0,0,3,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨155520,0,0,2,1,0,0,0,0,0,0,0,0,0⟩,
    ⟨103680,0,0,1,2,0,0,0,0,0,0,0,0,0⟩,
    ⟨20736,0,0,0,3,0,0,0,0,0,0,0,0,0⟩,
    ⟨207360,1,0,1,0,1,0,0,0,0,0,0,0,0⟩,
    ⟨103680,1,0,0,1,1,0,0,0,0,0,0,0,0⟩,
    ⟨-62208,0,0,0,1,0,0,0,0,0,0,0,0,1⟩] := by decide +kernel
  rw [q]
  norm_num [readPoly,upto,a,b]
#print axioms lowY

theorem lowV (y : Fin 13→K)
    (a : y 0=0) (b : y 3=0) :
    readPoly y (slice polV weights 6)= -497664*y 4 := by
  have q : slice polV weights 6=[⟨-2488320,3,0,0,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨7464960,1,0,1,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨3732480,1,0,0,1,0,0,0,0,0,0,0,0,0⟩,
    ⟨-497664,0,0,0,0,1,0,0,0,0,0,0,0,0⟩] := by decide +kernel
  rw [q]
  norm_num [readPoly,upto,a,b]
#print axioms lowV


end

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {V : Valuation K Γ} {x : Fin 13→K} {b : K} [CharP (ResidueField V.valuationSubring) 31]

theorem Equations.extra (e : Equations x b) (p : Scaling V weights x) (b0 : Leads p 0 b 9) :
    Extra p.head := by
  have U := p.lead polU 8 (by decide +kernel)
  have H := p.lead polH 4 (by decide +kernel)
  have Y := p.lead polY 12 (by decide +kernel)
  have B := p.lead polB 4 (by decide +kernel)
  have G := p.lead polG 4 (by decide +kernel)
  have M := p.lead polM 14 (by decide +kernel)
  have T := p.lead polV 6 (by decide +kernel)
  have g : Leads p 9 (x 11) (p.head 11) := Leads.coord p 11
  have f : Leads p 6 (x 4) (p.head 4) := Leads.coord p 4
  have q : Leads p 0 (2592:K) 2592 := Leads.of_nat p 2592
  have u : Leads p 0 (1728:K) 1728 := Leads.of_nat p 1728
  have v : Leads p 0 (62208:K) 62208 := Leads.of_nat p 62208
  have k : Leads p 0 (3:K) 3 := Leads.of_nat p 3
  constructor
  · have h := ((H.mul g).sub ((Y.mul f).advance (j:=13) (by decide))).zero e.pair
    rw [lowH,sub_zero,mul_assoc] at h
    exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr (cast31 (n:=62208) (by decide)))
  · intro a z
    have h := ((((v.mul g).mul M).advance (j:=18) (by decide)).sub (Y.mul T)).zero e.last
    rw [lowY _ a z,lowV _ a z] at h
    apply (mul_eq_zero.mp (show 497664*((-6912*p.head 4^2+103680*p.head 2^3)*p.head 4)=0 by
      linear_combination h)).resolve_left (cast31 (n:=497664) (by decide))
  intro a d
  have h := (((q.mul U).mul (B.sub ((k.mul b0).mul H))).add
    ((((u.mul g).mul H).mul G).advance (j:=12) (by decide))).zero e.first
  rw [lowU _ a d,lowB,lowH] at h
  have w : 223947366727680*p.head 3^3=0 := by linear_combination h
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp w).resolve_left
    (cast31 (n:=223947366727680) (by decide)))

#print axioms Equations.extra
end SCorner
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
