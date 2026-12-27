import SecondPoleLinkPeakDirectionShiftBounds
import SecondPoleLinkPeakDirectionRRatios

/- Integer expressions in the translated s=1 chart. The common factor
24 absorbs the shift of the b variable. -/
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

def polU : List PowerTerm :=[⟨-62208,4,0,0,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨-207360,2,0,1,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨-103680,2,0,0,1,0,0,0,0,0,0,0,0,0⟩,
    ⟨746496,4,0,0,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨12441600,2,0,1,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨-7464960,0,0,2,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨311040,0,0,2,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨6220800,2,0,0,1,0,0,0,0,0,0,1,0,0⟩,
    ⟨-7464960,0,0,1,1,0,0,0,0,0,0,1,0,0⟩,
    ⟨311040,0,0,1,1,0,0,0,0,0,0,0,0,0⟩,
    ⟨-1244160,0,0,0,2,0,0,0,0,0,0,1,0,0⟩,
    ⟨51840,0,0,0,2,0,0,0,0,0,0,0,0,0⟩]
#print axioms polU

theorem evalU {K : Type} [Field K] [CharZero K] (a : K) (z : Fin 11→K)
    (hw : z 7=1) :
    readPoly (translated false a (clearVec 0 1 z)) (polU)=24*detBase a 1 z := by
  norm_num [polU,readPoly,upto,translated,clearVec,detBase,hw]
  ring
#print axioms evalU

def polG : List PowerTerm :=[⟨-103680,2,0,0,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨6220800,2,0,0,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨-7464960,0,0,1,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨311040,0,0,1,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨-3732480,0,0,0,1,0,0,0,0,0,0,1,0,0⟩,
    ⟨155520,0,0,0,1,0,0,0,0,0,0,0,0,0⟩,
    ⟨186624,0,0,0,0,0,0,0,0,0,0,0,1,0⟩]
#print axioms polG

theorem evalG {K : Type} [Field K] [CharZero K] (a : K) (z : Fin 11→K)
    (hw : z 7=1) :
    readPoly (translated false a (clearVec 0 1 z)) (polG)=24*detSlope a 1 z := by
  norm_num [polG,readPoly,upto,translated,clearVec,detSlope,hw]
  ring
#print axioms evalG

def polH : List PowerTerm :=[⟨-207360,7,0,0,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨746496,5,0,1,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨6220800,3,0,2,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨-2488320,1,0,3,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨373248,5,0,0,1,0,0,0,0,0,0,0,0,0⟩,
    ⟨6220800,3,0,1,1,0,0,0,0,0,0,0,0,0⟩,
    ⟨-3732480,1,0,2,1,0,0,0,0,0,0,0,0,0⟩,
    ⟨2073600,3,0,0,2,0,0,0,0,0,0,0,0,0⟩,
    ⟨-2488320,1,0,1,2,0,0,0,0,0,0,0,0,0⟩,
    ⟨-497664,1,0,0,3,0,0,0,0,0,0,0,0,0⟩,
    ⟨-82944,4,0,0,0,1,0,0,0,0,0,0,0,0⟩,
    ⟨-373248,2,0,1,0,1,0,0,0,0,0,0,0,0⟩,
    ⟨124416,0,0,2,0,1,0,0,0,0,0,0,0,0⟩,
    ⟨-933120,2,0,0,1,1,0,0,0,0,0,0,0,0⟩,
    ⟨311040,0,0,1,1,1,0,0,0,0,0,0,0,0⟩,
    ⟨103680,0,0,0,2,1,0,0,0,0,0,0,0,0⟩,
    ⟨-20736,1,0,0,0,2,0,0,0,0,0,0,0,0⟩,
    ⟨-62208,0,0,0,1,0,0,0,0,0,0,0,0,0⟩]
#print axioms polH

theorem evalH {K : Type} [Field K] [CharZero K] (a : K) (z : Fin 11→K)
    (hs : z 5=1) :
    readPoly (translated false a (clearVec 0 1 z)) (polH)=24*detOne a 1 z := by
  norm_num [polH,readPoly,upto,translated,clearVec,detOne,hs]
  ring
#print axioms evalH

def polV : List PowerTerm :=[⟨-2488320,3,0,0,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨149299200,3,0,0,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨-179159040,1,0,1,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨7464960,1,0,1,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨-89579520,1,0,0,1,0,0,0,0,0,0,1,0,0⟩,
    ⟨3732480,1,0,0,1,0,0,0,0,0,0,0,0,0⟩,
    ⟨4478976,0,0,0,0,1,0,0,0,0,0,1,0,0⟩,
    ⟨-497664,0,0,0,0,1,0,0,0,0,0,0,0,0⟩,
    ⟨4478976,1,0,0,0,0,0,0,0,0,0,0,1,0⟩]
#print axioms polV

theorem evalV {K : Type} [Field K] [CharZero K] (a : K) (z : Fin 11→K)
    (hw : z 7=1) :
    readPoly (translated false a (clearVec 0 1 z)) (polV)=24*(24*(7776*z 8*z 2+a*detSlope a 1 z)-5*2592*z 2) := by
  norm_num [polV,readPoly,upto,translated,clearVec,detSlope,hw]
  ring
#print axioms evalV


end SCorner
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31


/- Integer expressions in the translated s=1 chart. The common factor
24 absorbs the shift of the b variable. -/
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

def polY : List PowerTerm :=[⟨200448,6,0,0,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨518400,4,0,1,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨-1555200,2,0,2,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨259200,4,0,0,1,0,0,0,0,0,0,0,0,0⟩,
    ⟨-1555200,2,0,1,1,0,0,0,0,0,0,0,0,0⟩,
    ⟨-259200,2,0,0,2,0,0,0,0,0,0,0,0,0⟩,
    ⟨-69120,3,0,0,0,1,0,0,0,0,0,0,0,0⟩,
    ⟨-6912,0,0,0,0,2,0,0,0,0,0,0,0,0⟩,
    ⟨-4437504,6,0,0,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨-46033920,4,0,1,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨48522240,2,0,2,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨-2488320,0,0,3,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨103680,0,0,3,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨-23016960,4,0,0,1,0,0,0,0,0,0,1,0,0⟩,
    ⟨48522240,2,0,1,1,0,0,0,0,0,0,1,0,0⟩,
    ⟨-3732480,0,0,2,1,0,0,0,0,0,0,1,0,0⟩,
    ⟨155520,0,0,2,1,0,0,0,0,0,0,0,0,0⟩,
    ⟨9953280,2,0,0,2,0,0,0,0,0,0,1,0,0⟩,
    ⟨-2488320,0,0,1,2,0,0,0,0,0,0,1,0,0⟩,
    ⟨103680,0,0,1,2,0,0,0,0,0,0,0,0,0⟩,
    ⟨-497664,0,0,0,3,0,0,0,0,0,0,1,0,0⟩,
    ⟨20736,0,0,0,3,0,0,0,0,0,0,0,0,0⟩,
    ⟨4147200,3,0,0,0,1,0,0,0,0,0,1,0,0⟩,
    ⟨-4976640,1,0,1,0,1,0,0,0,0,0,1,0,0⟩,
    ⟨207360,1,0,1,0,1,0,0,0,0,0,0,0,0⟩,
    ⟨-2488320,1,0,0,1,1,0,0,0,0,0,1,0,0⟩,
    ⟨103680,1,0,0,1,1,0,0,0,0,0,0,0,0⟩,
    ⟨103680,0,0,0,0,2,0,0,0,0,0,1,0,0⟩,
    ⟨-82944,4,0,0,0,0,0,0,0,0,0,0,1,0⟩,
    ⟨-373248,2,0,1,0,0,0,0,0,0,0,0,1,0⟩,
    ⟨124416,0,0,2,0,0,0,0,0,0,0,0,1,0⟩,
    ⟨-933120,2,0,0,1,0,0,0,0,0,0,0,1,0⟩,
    ⟨311040,0,0,1,1,0,0,0,0,0,0,0,1,0⟩,
    ⟨103680,0,0,0,2,0,0,0,0,0,0,0,1,0⟩,
    ⟨-62208,0,0,0,1,0,0,0,0,0,0,0,0,1⟩]
#print axioms polY

theorem evalY {K : Type} [Field K] [CharZero K] (a : K) (z : Fin 11→K)
    (hw : z 7=1) :
    readPoly (translated false a (clearVec 0 1 z)) (polY)=24*detTwo a 1 z := by
  norm_num [polY,readPoly,upto,translated,clearVec,detTwo,hw]
  ring
#print axioms evalY

def polB : List PowerTerm :=[⟨-312768,7,0,0,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨-93312,5,0,1,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨4510080,3,0,2,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨1166400,5,0,0,1,0,0,0,0,0,0,0,0,0⟩,
    ⟨362880,3,0,1,1,0,0,0,0,0,0,0,0,0⟩,
    ⟨-1123200,3,0,0,2,0,0,0,0,0,0,0,0,0⟩,
    ⟨44928,4,0,0,0,1,0,0,0,0,0,0,0,0⟩,
    ⟨-575424,2,0,1,0,1,0,0,0,0,0,0,0,0⟩,
    ⟨-194400,2,0,0,1,1,0,0,0,0,0,0,0,0⟩,
    ⟨16416,1,0,0,0,2,0,0,0,0,0,0,0,0⟩,
    ⟨6635520,7,0,0,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨73903104,5,0,1,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨-179159040,3,0,2,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨37324800,1,0,3,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨-1555200,1,0,3,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨-37324800,5,0,0,1,0,0,0,0,0,0,1,0,0⟩,
    ⟨-64696320,3,0,1,1,0,0,0,0,0,0,1,0,0⟩,
    ⟨29859840,1,0,2,1,0,0,0,0,0,0,1,0,0⟩,
    ⟨-1244160,1,0,2,1,0,0,0,0,0,0,0,0,0⟩,
    ⟨8294400,3,0,0,2,0,0,0,0,0,0,1,0,0⟩,
    ⟨12441600,1,0,1,2,0,0,0,0,0,0,1,0,0⟩,
    ⟨-518400,1,0,1,2,0,0,0,0,0,0,0,0,0⟩,
    ⟨2488320,1,0,0,3,0,0,0,0,0,0,1,0,0⟩,
    ⟨-103680,1,0,0,3,0,0,0,0,0,0,0,0,0⟩,
    ⟨-7299072,4,0,0,0,1,0,0,0,0,0,1,0,0⟩,
    ⟨21275136,2,0,1,0,1,0,0,0,0,0,1,0,0⟩,
    ⟨-2115072,0,0,2,0,1,0,0,0,0,0,1,0,0⟩,
    ⟨88128,0,0,2,0,1,0,0,0,0,0,0,0,0⟩,
    ⟨8398080,2,0,0,1,1,0,0,0,0,0,1,0,0⟩,
    ⟨-1555200,0,0,1,1,1,0,0,0,0,0,1,0,0⟩,
    ⟨64800,0,0,1,1,1,0,0,0,0,0,0,0,0⟩,
    ⟨-518400,0,0,0,2,1,0,0,0,0,0,1,0,0⟩,
    ⟨21600,0,0,0,2,1,0,0,0,0,0,0,0,0⟩,
    ⟨-580608,1,0,0,0,2,0,0,0,0,0,1,0,0⟩,
    ⟨311040,0,0,0,1,0,0,0,0,0,0,1,0,0⟩,
    ⟨-12960,0,0,0,1,0,0,0,0,0,0,0,0,0⟩,
    ⟨3027456,3,0,1,0,0,0,0,0,0,0,0,1,0⟩,
    ⟨-2115072,1,0,2,0,0,0,0,0,0,0,0,1,0⟩,
    ⟨-725760,3,0,0,1,0,0,0,0,0,0,0,1,0⟩,
    ⟨-1555200,1,0,1,1,0,0,0,0,0,0,0,1,0⟩,
    ⟨-518400,1,0,0,2,0,0,0,0,0,0,0,1,0⟩,
    ⟨-248832,2,0,0,0,1,0,0,0,0,0,0,1,0⟩,
    ⟨124416,0,0,1,0,1,0,0,0,0,0,0,1,0⟩,
    ⟨82944,0,0,0,1,1,0,0,0,0,0,0,1,0⟩,
    ⟨311040,1,0,0,1,0,0,0,0,0,0,0,0,1⟩]
#print axioms polB

theorem evalB {K : Type} [Field K] [CharZero K] (a : K) (z : Fin 11→K)
    (hs : z 5=1) (hw : z 7=1) :
    readPoly (translated false a (clearVec 0 1 z)) (polB)=24*detThree a 1 z := by
  norm_num [polB,readPoly,upto,translated,clearVec,detThree,hs,hw]
  ring
#print axioms evalB

def polM : List PowerTerm :=[⟨-6469632,7,0,0,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨-5971968,5,0,1,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨77137920,3,0,2,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨26127360,5,0,0,1,0,0,0,0,0,0,0,0,0⟩,
    ⟨-22394880,3,0,1,1,0,0,0,0,0,0,0,0,0⟩,
    ⟨-37324800,3,0,0,2,0,0,0,0,0,0,0,0,0⟩,
    ⟨1492992,4,0,0,0,1,0,0,0,0,0,0,0,0⟩,
    ⟨-11943936,2,0,1,0,1,0,0,0,0,0,0,0,0⟩,
    ⟨497664,1,0,0,0,2,0,0,0,0,0,0,0,0⟩,
    ⟨159252480,7,0,0,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨1773674496,5,0,1,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨-4299816960,3,0,2,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨895795200,1,0,3,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨-24883200,1,0,3,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨-895795200,5,0,0,1,0,0,0,0,0,0,1,0,0⟩,
    ⟨-1552711680,3,0,1,1,0,0,0,0,0,0,1,0,0⟩,
    ⟨716636160,1,0,2,1,0,0,0,0,0,0,1,0,0⟩,
    ⟨-11197440,1,0,2,1,0,0,0,0,0,0,0,0,0⟩,
    ⟨199065600,3,0,0,2,0,0,0,0,0,0,1,0,0⟩,
    ⟨298598400,1,0,1,2,0,0,0,0,0,0,1,0,0⟩,
    ⟨59719680,1,0,0,3,0,0,0,0,0,0,1,0,0⟩,
    ⟨-175177728,4,0,0,0,1,0,0,0,0,0,1,0,0⟩,
    ⟨510603264,2,0,1,0,1,0,0,0,0,0,1,0,0⟩,
    ⟨-50761728,0,0,2,0,1,0,0,0,0,0,1,0,0⟩,
    ⟨1492992,0,0,2,0,1,0,0,0,0,0,0,0,0⟩,
    ⟨201553920,2,0,0,1,1,0,0,0,0,0,1,0,0⟩,
    ⟨-37324800,0,0,1,1,1,0,0,0,0,0,1,0,0⟩,
    ⟨-12441600,0,0,0,2,1,0,0,0,0,0,1,0,0⟩,
    ⟨-13934592,1,0,0,0,2,0,0,0,0,0,1,0,0⟩,
    ⟨7464960,0,0,0,1,0,0,0,0,0,0,1,0,0⟩,
    ⟨72658944,3,0,1,0,0,0,0,0,0,0,0,1,0⟩,
    ⟨-50761728,1,0,2,0,0,0,0,0,0,0,0,1,0⟩,
    ⟨-17418240,3,0,0,1,0,0,0,0,0,0,0,1,0⟩,
    ⟨-37324800,1,0,1,1,0,0,0,0,0,0,0,1,0⟩,
    ⟨-12441600,1,0,0,2,0,0,0,0,0,0,0,1,0⟩,
    ⟨-5971968,2,0,0,0,1,0,0,0,0,0,0,1,0⟩,
    ⟨2985984,0,0,1,0,1,0,0,0,0,0,0,1,0⟩,
    ⟨1990656,0,0,0,1,1,0,0,0,0,0,0,1,0⟩,
    ⟨7464960,1,0,0,1,0,0,0,0,0,0,0,0,1⟩]
#print axioms polM

theorem evalM {K : Type} [Field K] [CharZero K] (a : K) (z : Fin 11→K)
    (hs : z 5=1) (hw : z 7=1) :
    readPoly (translated false a (clearVec 0 1 z)) (polM)=24*(24*detThree a 1 z-5*detOne a 1 z) := by
  norm_num [polM,readPoly,upto,translated,clearVec,detOne,detThree,hs,hw]
  ring
#print axioms evalM


end SCorner
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31


/- The three eliminants use the original first four equations. In the
last one the x terms in 24 B − 5 H cancel exactly over the integers.
This raises the first possible degree by ten, so a second rescaling of
the s=1 chart is unnecessary. -/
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

def weights : Fin 13→ℕ := ![2,0,4,4,6,3,0,0,12,0,10,9,8]

variable {K : Type} [Field K]

structure Equations (x : Fin 13→K) (b : K) : Prop where
  l : x 1=1
  u : x 6=0
  s : x 7=1
  w : x 9=1
  origin : readPoly x (raw false 0)=0
  rows : ∀ j : Fin 11,4 ≤ j.val → readPoly x (raw false j)=0
  first : 2592*readPoly x polU*(readPoly x polB-3*b*readPoly x polH)+
    1728*x 11*readPoly x polH*readPoly x polG=0
  pair : readPoly x polH*x 11-readPoly x polY*x 4=0
  last : 62208*x 11*readPoly x polM-readPoly x polY*readPoly x polV=0

theorem erase (a : K) (z : Fin 11→K) (j : Fin 11) (hj : uDeg j=0) :
    liftRow a 1 (clearVec 0 1 z) j=liftRow a 1 z j := by
  unfold liftRow
  congr 1
  apply List.map_congr_left
  intro m hm
  have h : m.e 4≤uDeg j := (degrees j m hm).2.2.1
  have u : m.e 4=0 := by omega
  rw [liftTerm,liftTerm,clear_value,u,pow_zero]
  simp only [one_pow,one_mul]

theorem equations [CharZero K] (a : K) (z : Fin 11→K) (hs : z 5=1) (hw : z 7=1)
    (p : ∀ j,liftRow a 1 z j=0) :
    Equations (translated false a (clearVec 0 1 z)) (z 8) := by
  have e1 := p 1
  have e2 := p 2
  have e3 := p 3
  rw [det_original_1] at e1
  rw [det_original_2] at e2
  rw [det_original_3] at e3
  have h := detX_zero a 1 z p
  unfold detX at h
  refine ⟨rfl,zero_mul _,hs,hw,?_,?_,?_,?_,?_⟩
  · rw [raw_value,erase a z 0 rfl,p,mul_zero]
  · intro j hj
    have hu : uDeg j=0 := by simp [uDeg,useU,show ¬j.val≤3 by omega]
    rw [raw_value,erase a z j hu,p,mul_zero]
  · rw [evalU a z hw,evalB a z hs hw,evalH a z hs,evalG a z hw]
    change 2592*(24*detBase a 1 z)*(24*detThree a 1 z-3*z 8*(24*detOne a 1 z))+
      1728*z 9*(24*detOne a 1 z)*(24*detSlope a 1 z)=0
    linear_combination 576*h
  · rw [evalH a z hs,evalY a z hw]
    change 24*detOne a 1 z*z 9-24*detTwo a 1 z*z 2=0
    linear_combination 24*z 9*e1-24*z 2*e2
  rw [evalM a z hs hw,evalY a z hw,evalV a z hw]
  change 62208*z 9*(24*(24*detThree a 1 z-5*detOne a 1 z))-
    24*detTwo a 1 z*(24*(24*(7776*z 8*z 2+a*detSlope a 1 z)-5*2592*z 2))=0
  linear_combination 576*(2592*z 9*(24*e3-5*e1)-
    (24*(7776*z 8*z 2+a*detSlope a 1 z)-5*2592*z 2)*e2)

#print axioms weights
#print axioms erase
#print axioms equations
end SCorner
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
