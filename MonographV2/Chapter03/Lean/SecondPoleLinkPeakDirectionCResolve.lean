import SecondPoleLinkPeakDirectionCParts
import SecondPoleLinkPeakDirectionRRatios

/- Exact triangular correction in the c-pole chart with A=1. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.Balanced (Term Codes evalTerms termEval decode key_prod)
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 65000

open IsLocalRing
open MultiplicationBudget.BReflection.Balanced (ground ground_lift ground_small)

def blockX : Fin 3→List PowerTerm :=
  ![[⟨15552,0,2,0,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨259200,0,1,1,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨-155520,0,0,2,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨86400,0,1,0,1,0,0,0,0,0,0,0,0,0⟩,
    ⟨-103680,0,0,1,1,0,0,0,0,0,0,0,0,0⟩,
    ⟨-20736,0,0,0,2,0,0,0,0,0,0,0,0,0⟩,
    ⟨-38880,0,1,0,0,1,0,0,0,0,0,0,0,0⟩,
    ⟨12960,0,0,1,0,1,0,0,0,0,0,0,0,0⟩,
    ⟨4320,0,0,0,1,1,0,0,0,0,0,0,0,0⟩,
    ⟨-2592,0,0,0,0,0,0,0,1,0,0,0,0,0⟩],
   [⟨-29160,0,1,0,0,0,0,0,0,0,1,0,0,0⟩,
    ⟨19440,0,0,1,0,0,0,0,0,0,1,0,0,0⟩,
    ⟨6480,0,0,0,1,0,0,0,0,0,1,0,0,0⟩,
    ⟨-613440,0,2,0,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨984960,0,1,1,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨-155520,0,0,2,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨414720,0,1,0,1,0,0,0,0,0,0,1,0,0⟩,
    ⟨-103680,0,0,1,1,0,0,0,0,0,0,1,0,0⟩,
    ⟨-20736,0,0,0,2,0,0,0,0,0,0,1,0,0⟩,
    ⟨-34560,0,1,0,0,1,0,0,0,0,0,1,0,0⟩,
    ⟨-38880,0,1,0,0,0,0,0,0,0,0,0,1,0⟩,
    ⟨12960,0,0,1,0,0,0,0,0,0,0,0,1,0⟩,
    ⟨4320,0,0,0,1,0,0,0,0,0,0,0,1,0⟩,
    ⟨-2592,0,0,0,0,0,0,0,0,0,0,0,0,1⟩],
   [⟨-16200,0,1,0,0,0,0,0,0,0,1,0,0,0⟩,
    ⟨-97200,0,0,1,0,0,0,0,0,0,1,0,0,0⟩,
    ⟨-32400,0,0,0,1,0,0,0,0,0,1,0,0,0⟩,
    ⟨6480,0,0,0,0,1,0,0,0,0,1,0,0,0⟩,
    ⟨-1866240,0,2,0,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨-207360,0,1,1,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨933120,0,0,2,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨345600,0,1,0,1,0,0,0,0,0,0,1,0,0⟩,
    ⟨518400,0,0,1,1,0,0,0,0,0,0,1,0,0⟩,
    ⟨103680,0,0,0,2,0,0,0,0,0,0,1,0,0⟩,
    ⟨142560,0,1,0,0,1,0,0,0,0,0,1,0,0⟩,
    ⟨-64800,0,0,1,0,1,0,0,0,0,0,1,0,0⟩,
    ⟨-21600,0,0,0,1,1,0,0,0,0,0,1,0,0⟩,
    ⟨-155520,0,0,0,0,0,0,1,0,0,0,1,0,0⟩,
    ⟨12960,0,0,0,0,0,0,0,1,0,0,1,0,0⟩,
    ⟨-30240,0,1,0,0,0,0,0,0,0,0,0,1,0⟩,
    ⟨-64800,0,0,1,0,0,0,0,0,0,0,0,1,0⟩,
    ⟨-21600,0,0,0,1,0,0,0,0,0,0,0,1,0⟩,
    ⟨3456,0,0,0,0,1,0,0,0,0,0,0,1,0⟩,
    ⟨12960,0,0,0,0,0,0,0,0,0,0,0,0,1⟩,
    ⟨207360,0,0,0,0,0,1,0,0,0,0,1,0,0⟩]]
#print axioms blockX

def blockS : Fin 3→List PowerTerm :=
  ![[⟨-5184,0,1,0,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨-10368,0,0,1,0,0,0,0,0,0,0,0,0,0⟩],
   [⟨1296,0,0,0,0,0,0,0,0,0,1,0,0,0⟩,
    ⟨31104,0,1,0,0,0,0,0,0,0,0,1,0,0⟩],
   [⟨-3240,0,0,0,0,0,0,0,0,0,1,0,0,0⟩,
    ⟨-51840,0,1,0,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨51840,0,0,1,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨-3456,0,0,0,0,0,0,0,0,0,0,0,1,0⟩]]
#print axioms blockS

def blockR : Fin 3→List PowerTerm :=
  ![[],
   [⟨15552,0,1,0,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨-10368,0,0,1,0,0,0,0,0,0,0,0,0,0⟩],
   [⟨-17280,0,1,0,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨51840,0,0,1,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨-3456,0,0,0,0,1,0,0,0,0,0,0,0,0⟩]]
#print axioms blockR

def blockM : Fin 3→List PowerTerm :=
  ![[⟨2592,0,0,0,0,1,0,0,0,0,0,0,0,0⟩],
   [⟨2592,0,0,0,0,0,0,0,0,0,0,0,1,0⟩],
   [⟨6480,0,0,0,0,0,0,0,0,0,1,0,0,0⟩,
    ⟨259200,0,1,0,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨-311040,0,0,1,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨7776,0,0,0,0,1,0,0,0,0,0,1,0,0⟩,
    ⟨7776,0,0,0,0,0,0,0,0,0,0,0,1,0⟩]]
#print axioms blockM

def lo (j : Fin 3) : Fin 11 := ⟨j.val+1,by omega⟩
def hi (j : Fin 3) : Fin 11 := ⟨j.val+8,by omega⟩

variable {K : Type} [CommRing K]

def readC (l : K) (z : Fin 11→K) (p : List PowerTerm) := readPoly (packed 1 l z) p
def J (l : K) (z : Fin 11→K) := 6480*z 7-311040*z 0*z 8+259200*l*z 8-51840*z 1*z 8

theorem intercept0 (l : K) (z : Fin 11→K) :
    constantPart 1 l z 0=leadW l z*z 7+leadB l z*z 8+1728*z 2*z 9 := by
  have a : fixedC (powers 0)=[⟨-1296,5,1,0,0,0,0,0,0,0,1,0,0,0⟩,
    ⟨12960,3,0,1,0,0,0,0,0,0,1,0,0,0⟩,
    ⟨6480,3,0,0,1,0,0,0,0,0,1,0,0,0⟩,
    ⟨31104,5,2,0,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨518400,3,1,1,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨-311040,1,0,2,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨259200,3,1,0,1,0,0,0,0,0,0,1,0,0⟩,
    ⟨-311040,1,0,1,1,0,0,0,0,0,0,1,0,0⟩,
    ⟨-51840,1,0,0,2,0,0,0,0,0,0,1,0,0⟩,
    ⟨1728,0,0,0,0,1,0,0,0,0,0,0,1,0⟩] := by decide +kernel
  rw [constantPart,a]
  norm_num [readPoly,upto,packed,leadW,leadB]
  ring

theorem coeff4 (l : K) (z : Fin 11→K) : coefficient 1 l z 4= -103680*z 1*z 8 := by
  have a : slopeC (powers 4)=[⟨-103680,1,0,0,1,0,0,0,0,0,0,1,0,0⟩] := by decide +kernel
  rw [coefficient,a]
  norm_num [readPoly,upto,packed]

theorem coeff5 (l : K) (z : Fin 11→K) : coefficient 1 l z 5=5184*z 5 := by
  have a : slopeC (powers 5)=[⟨5184,0,0,0,0,0,0,0,1,0,0,0,0,0⟩] := by decide +kernel
  rw [coefficient,a]
  norm_num [readPoly,upto,packed]

theorem coeff6 (l : K) (z : Fin 11→K) : coefficient 1 l z 6=207360*l*z 1*z 8+5184*z 10 := by
  have a : slopeC (powers 6)=[⟨207360,2,1,0,1,0,0,0,0,0,0,1,0,0⟩,
    ⟨5184,0,0,0,0,0,0,0,0,0,0,0,0,1⟩] := by decide +kernel
  rw [coefficient,a]
  norm_num [readPoly,upto,packed]
  ring

theorem coeff7 (l : K) (z : Fin 11→K) :
    coefficient 1 l z 7+2*coefficient 1 l z 6+2*z 8*coefficient 1 l z 5+
      (l+2*z 0)*coefficient 1 l z 4+constantPart 1 l z 0=z 1*J l z := by
  have a : slopeC (powers 7)=[⟨1296,5,1,0,0,0,0,0,0,0,1,0,0,0⟩,
    ⟨-12960,3,0,1,0,0,0,0,0,0,1,0,0,0⟩,
    ⟨-31104,5,2,0,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨-518400,3,1,1,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨311040,1,0,2,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨-311040,3,1,0,1,0,0,0,0,0,0,1,0,0⟩,
    ⟨207360,1,0,1,1,0,0,0,0,0,0,1,0,0⟩,
    ⟨-10368,0,0,0,0,0,0,0,1,0,0,1,0,0⟩,
    ⟨-1728,0,0,0,0,1,0,0,0,0,0,0,1,0⟩,
    ⟨-10368,1,0,0,0,0,0,0,0,0,0,0,0,1⟩] := by decide +kernel
  rw [intercept0,coeff4,coeff5,coeff6,coefficient,a]
  norm_num [readPoly,upto,packed,J,leadW,leadB]
  ring

theorem M0 (l : K) (z : Fin 11→K) : readC l z (blockM 0)=2592*z 2 := by
  norm_num [readC,blockM,readPoly,upto,packed]

theorem M1 (l : K) (z : Fin 11→K) : readC l z (blockM 1)=2592*z 9 := by
  norm_num [readC,blockM,readPoly,upto,packed]

theorem M2 (l : K) (z : Fin 11→K) : readC l z (blockM 2)=
    6480*z 7+(259200*l-311040*z 0)*z 8+7776*z 2*z 8+7776*z 9 := by
  norm_num [readC,blockM,readPoly,upto,packed]
  ring

theorem compensate0 (l : K) (z : Fin 11→K) :
    coefficient 1 l z 8+constantPart 1 l z 1=
      z 1*readC l z (blockX 0)+z 5*readC l z (blockS 0)+
      z 10*readC l z (blockR 0)+(z 4-2*z 3)*readC l z (blockM 0) := by
  have a : fixedC (powers 1)=[⟨-8640,7,3,0,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨31104,5,2,1,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨259200,3,1,2,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨-103680,1,0,3,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨15552,5,2,0,1,0,0,0,0,0,0,0,0,0⟩,
    ⟨259200,3,1,1,1,0,0,0,0,0,0,0,0,0⟩,
    ⟨-155520,1,0,2,1,0,0,0,0,0,0,0,0,0⟩,
    ⟨86400,3,1,0,2,0,0,0,0,0,0,0,0,0⟩,
    ⟨-103680,1,0,1,2,0,0,0,0,0,0,0,0,0⟩,
    ⟨-20736,1,0,0,3,0,0,0,0,0,0,0,0,0⟩,
    ⟨-3456,4,2,0,0,1,0,0,0,0,0,0,0,0⟩,
    ⟨-15552,2,1,1,0,1,0,0,0,0,0,0,0,0⟩,
    ⟨5184,0,0,2,0,1,0,0,0,0,0,0,0,0⟩,
    ⟨-38880,2,1,0,1,1,0,0,0,0,0,0,0,0⟩,
    ⟨12960,0,0,1,1,1,0,0,0,0,0,0,0,0⟩,
    ⟨4320,0,0,0,2,1,0,0,0,0,0,0,0,0⟩,
    ⟨-864,1,1,0,0,2,0,0,0,0,0,0,0,0⟩,
    ⟨2592,0,0,0,0,1,0,1,0,0,0,0,0,0⟩,
    ⟨-2592,0,0,0,1,0,0,0,1,0,0,0,0,0⟩] := by decide +kernel
  have b : slopeC (powers 8)=[⟨8640,7,3,0,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨-31104,5,2,1,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨-259200,3,1,2,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨103680,1,0,3,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨3456,4,2,0,0,1,0,0,0,0,0,0,0,0⟩,
    ⟨15552,2,1,1,0,1,0,0,0,0,0,0,0,0⟩,
    ⟨-5184,0,0,2,0,1,0,0,0,0,0,0,0,0⟩,
    ⟨864,1,1,0,0,2,0,0,0,0,0,0,0,0⟩,
    ⟨-5184,0,0,0,0,1,1,0,0,0,0,0,0,0⟩,
    ⟨-5184,2,1,0,0,0,0,0,1,0,0,0,0,0⟩,
    ⟨-10368,0,0,1,0,0,0,0,1,0,0,0,0,0⟩] := by decide +kernel
  rw [coefficient,constantPart,a,b]
  norm_num [readC,readPoly,upto,packed,blockX,blockS,blockR,blockM]
  ring

theorem compensate1 (l : K) (z : Fin 11→K) :
    coefficient 1 l z 9+constantPart 1 l z 2=
      z 1*readC l z (blockX 1)+z 5*readC l z (blockS 1)+
      z 10*readC l z (blockR 1)+(z 4-2*z 3)*readC l z (blockM 1) := by
  have a : fixedC (powers 2)=[⟨648,6,2,0,0,0,0,0,0,0,1,0,0,0⟩,
    ⟨-58320,4,1,1,0,0,0,0,0,0,1,0,0,0⟩,
    ⟨19440,2,0,2,0,0,0,0,0,0,1,0,0,0⟩,
    ⟨-29160,4,1,0,1,0,0,0,0,0,1,0,0,0⟩,
    ⟨19440,2,0,1,1,0,0,0,0,0,1,0,0,0⟩,
    ⟨6480,2,0,0,2,0,0,0,0,0,1,0,0,0⟩,
    ⟨4320,3,1,0,0,1,0,0,0,0,1,0,0,0⟩,
    ⟨-108,0,0,0,0,2,0,0,0,0,1,0,0,0⟩,
    ⟨-184896,6,3,0,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨-1918080,4,2,1,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨2021760,2,1,2,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨-103680,0,0,3,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨-959040,4,2,0,1,0,0,0,0,0,0,1,0,0⟩,
    ⟨2021760,2,1,1,1,0,0,0,0,0,0,1,0,0⟩,
    ⟨-155520,0,0,2,1,0,0,0,0,0,0,1,0,0⟩,
    ⟨414720,2,1,0,2,0,0,0,0,0,0,1,0,0⟩,
    ⟨-103680,0,0,1,2,0,0,0,0,0,0,1,0,0⟩,
    ⟨-20736,0,0,0,3,0,0,0,0,0,0,1,0,0⟩,
    ⟨172800,3,2,0,0,1,0,0,0,0,0,1,0,0⟩,
    ⟨-207360,1,1,1,0,1,0,0,0,0,0,1,0,0⟩,
    ⟨-103680,1,1,0,1,1,0,0,0,0,0,1,0,0⟩,
    ⟨4320,0,1,0,0,2,0,0,0,0,0,1,0,0⟩,
    ⟨-3456,4,2,0,0,0,0,0,0,0,0,0,1,0⟩,
    ⟨-15552,2,1,1,0,0,0,0,0,0,0,0,1,0⟩,
    ⟨5184,0,0,2,0,0,0,0,0,0,0,0,1,0⟩,
    ⟨-38880,2,1,0,1,0,0,0,0,0,0,0,1,0⟩,
    ⟨12960,0,0,1,1,0,0,0,0,0,0,0,1,0⟩,
    ⟨4320,0,0,0,2,0,0,0,0,0,0,0,1,0⟩,
    ⟨2592,0,0,0,0,0,0,1,0,0,0,0,1,0⟩,
    ⟨-2592,0,0,0,1,0,0,0,0,0,0,0,0,1⟩] := by decide +kernel
  have b : slopeC (powers 9)=[⟨-648,6,2,0,0,0,0,0,0,0,1,0,0,0⟩,
    ⟨58320,4,1,1,0,0,0,0,0,0,1,0,0,0⟩,
    ⟨-19440,2,0,2,0,0,0,0,0,0,1,0,0,0⟩,
    ⟨-4320,3,1,0,0,1,0,0,0,0,1,0,0,0⟩,
    ⟨108,0,0,0,0,2,0,0,0,0,1,0,0,0⟩,
    ⟨1296,1,0,0,0,0,0,0,1,0,1,0,0,0⟩,
    ⟨184896,6,3,0,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨1918080,4,2,1,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨-2021760,2,1,2,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨103680,0,0,3,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨345600,4,2,0,1,0,0,0,0,0,0,1,0,0⟩,
    ⟨-1036800,2,1,1,1,0,0,0,0,0,0,1,0,0⟩,
    ⟨-172800,3,2,0,0,1,0,0,0,0,0,1,0,0⟩,
    ⟨207360,1,1,1,0,1,0,0,0,0,0,1,0,0⟩,
    ⟨69120,1,1,0,1,1,0,0,0,0,0,1,0,0⟩,
    ⟨-4320,0,1,0,0,2,0,0,0,0,0,1,0,0⟩,
    ⟨31104,1,1,0,0,0,0,0,1,0,0,1,0,0⟩,
    ⟨3456,4,2,0,0,0,0,0,0,0,0,0,1,0⟩,
    ⟨15552,2,1,1,0,0,0,0,0,0,0,0,1,0⟩,
    ⟨-5184,0,0,2,0,0,0,0,0,0,0,0,1,0⟩,
    ⟨-5184,0,0,0,0,0,1,0,0,0,0,0,1,0⟩,
    ⟨15552,2,1,0,0,0,0,0,0,0,0,0,0,1⟩,
    ⟨-10368,0,0,1,0,0,0,0,0,0,0,0,0,1⟩] := by decide +kernel
  rw [coefficient,constantPart,a,b]
  norm_num [readC,readPoly,upto,packed,blockX,blockS,blockR,blockM]
  ring

theorem compensate2 (l : K) (z : Fin 11→K) :
    coefficient 1 l z 10+constantPart 1 l z 3=
      z 1*readC l z (blockX 2)+z 5*readC l z (blockS 2)+
      z 10*readC l z (blockR 2)+(z 4-2*z 3)*readC l z (blockM 2) := by
  have a : fixedC (powers 3)=[⟨-1512,7,2,0,0,0,0,0,0,0,1,0,0,0⟩,
    ⟨124416,5,1,1,0,0,0,0,0,0,1,0,0,0⟩,
    ⟨-123120,3,0,2,0,0,0,0,0,0,1,0,0,0⟩,
    ⟨-16200,5,1,0,1,0,0,0,0,0,1,0,0,0⟩,
    ⟨-97200,3,0,1,1,0,0,0,0,0,1,0,0,0⟩,
    ⟨-32400,3,0,0,2,0,0,0,0,0,1,0,0,0⟩,
    ⟨-10800,4,1,0,0,1,0,0,0,0,1,0,0,0⟩,
    ⟨12960,2,0,1,0,1,0,0,0,0,1,0,0,0⟩,
    ⟨6480,2,0,0,1,1,0,0,0,0,1,0,0,0⟩,
    ⟨-324,1,0,0,0,2,0,0,0,0,1,0,0,0⟩,
    ⟨6480,3,0,0,0,0,0,1,0,0,1,0,0,0⟩,
    ⟨276480,7,3,0,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨3079296,5,2,1,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨-7464960,3,1,2,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨1555200,1,0,3,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨-1555200,5,2,0,1,0,0,0,0,0,0,1,0,0⟩,
    ⟨-2695680,3,1,1,1,0,0,0,0,0,0,1,0,0⟩,
    ⟨1244160,1,0,2,1,0,0,0,0,0,0,1,0,0⟩,
    ⟨345600,3,1,0,2,0,0,0,0,0,0,1,0,0⟩,
    ⟨518400,1,0,1,2,0,0,0,0,0,0,1,0,0⟩,
    ⟨103680,1,0,0,3,0,0,0,0,0,0,1,0,0⟩,
    ⟨-304128,4,2,0,0,1,0,0,0,0,0,1,0,0⟩,
    ⟨886464,2,1,1,0,1,0,0,0,0,0,1,0,0⟩,
    ⟨-88128,0,0,2,0,1,0,0,0,0,0,1,0,0⟩,
    ⟨349920,2,1,0,1,1,0,0,0,0,0,1,0,0⟩,
    ⟨-64800,0,0,1,1,1,0,0,0,0,0,1,0,0⟩,
    ⟨-21600,0,0,0,2,1,0,0,0,0,0,1,0,0⟩,
    ⟨-24192,1,1,0,0,2,0,0,0,0,0,1,0,0⟩,
    ⟨259200,3,1,0,0,0,0,1,0,0,0,1,0,0⟩,
    ⟨-311040,1,0,1,0,0,0,1,0,0,0,1,0,0⟩,
    ⟨-155520,1,0,0,1,0,0,1,0,0,0,1,0,0⟩,
    ⟨7776,0,0,0,0,1,0,1,0,0,0,1,0,0⟩,
    ⟨12960,0,0,0,1,0,0,0,1,0,0,1,0,0⟩,
    ⟨126144,3,1,1,0,0,0,0,0,0,0,0,1,0⟩,
    ⟨-88128,1,0,2,0,0,0,0,0,0,0,0,1,0⟩,
    ⟨-30240,3,1,0,1,0,0,0,0,0,0,0,1,0⟩,
    ⟨-64800,1,0,1,1,0,0,0,0,0,0,0,1,0⟩,
    ⟨-21600,1,0,0,2,0,0,0,0,0,0,0,1,0⟩,
    ⟨-10368,2,1,0,0,1,0,0,0,0,0,0,1,0⟩,
    ⟨5184,0,0,1,0,1,0,0,0,0,0,0,1,0⟩,
    ⟨3456,0,0,0,1,1,0,0,0,0,0,0,1,0⟩,
    ⟨7776,1,0,0,0,0,0,1,0,0,0,0,1,0⟩,
    ⟨12960,1,0,0,1,0,0,0,0,0,0,0,0,1⟩] := by decide +kernel
  have b : slopeC (powers 10)=[⟨1512,7,2,0,0,0,0,0,0,0,1,0,0,0⟩,
    ⟨-124416,5,1,1,0,0,0,0,0,0,1,0,0,0⟩,
    ⟨123120,3,0,2,0,0,0,0,0,0,1,0,0,0⟩,
    ⟨10800,4,1,0,0,1,0,0,0,0,1,0,0,0⟩,
    ⟨-12960,2,0,1,0,1,0,0,0,0,1,0,0,0⟩,
    ⟨324,1,0,0,0,2,0,0,0,0,1,0,0,0⟩,
    ⟨-12960,3,0,0,0,0,1,0,0,0,1,0,0,0⟩,
    ⟨-3240,2,0,0,0,0,0,0,1,0,1,0,0,0⟩,
    ⟨-276480,7,3,0,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨-3079296,5,2,1,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨7464960,3,1,2,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨-1555200,1,0,3,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨-311040,5,2,0,1,0,0,0,0,0,0,1,0,0⟩,
    ⟨2488320,3,1,1,1,0,0,0,0,0,0,1,0,0⟩,
    ⟨-311040,1,0,2,1,0,0,0,0,0,0,1,0,0⟩,
    ⟨304128,4,2,0,0,1,0,0,0,0,0,1,0,0⟩,
    ⟨-886464,2,1,1,0,1,0,0,0,0,0,1,0,0⟩,
    ⟨88128,0,0,2,0,1,0,0,0,0,0,1,0,0⟩,
    ⟨-207360,2,1,0,1,1,0,0,0,0,0,1,0,0⟩,
    ⟨24192,1,1,0,0,2,0,0,0,0,0,1,0,0⟩,
    ⟨-518400,3,1,0,0,0,1,0,0,0,0,1,0,0⟩,
    ⟨622080,1,0,1,0,0,1,0,0,0,0,1,0,0⟩,
    ⟨207360,1,0,0,1,0,1,0,0,0,0,1,0,0⟩,
    ⟨-15552,0,0,0,0,1,1,0,0,0,0,1,0,0⟩,
    ⟨-51840,2,1,0,0,0,0,0,1,0,0,1,0,0⟩,
    ⟨51840,0,0,1,0,0,0,0,1,0,0,1,0,0⟩,
    ⟨-126144,3,1,1,0,0,0,0,0,0,0,0,1,0⟩,
    ⟨88128,1,0,2,0,0,0,0,0,0,0,0,1,0⟩,
    ⟨10368,2,1,0,0,1,0,0,0,0,0,0,1,0⟩,
    ⟨-5184,0,0,1,0,1,0,0,0,0,0,0,1,0⟩,
    ⟨-15552,1,0,0,0,0,1,0,0,0,0,0,1,0⟩,
    ⟨-3456,0,0,0,0,0,0,0,1,0,0,0,1,0⟩,
    ⟨-17280,3,1,0,0,0,0,0,0,0,0,0,0,1⟩,
    ⟨51840,1,0,1,0,0,0,0,0,0,0,0,0,1⟩,
    ⟨-3456,0,0,0,0,1,0,0,0,0,0,0,0,1⟩] := by decide +kernel
  rw [coefficient,constantPart,a,b]
  norm_num [readC,readPoly,upto,packed,blockX,blockS,blockR,blockM]
  ring

theorem compensate (l : K) (z : Fin 11→K) (j : Fin 3) :
    coefficient 1 l z (hi j)+constantPart 1 l z (lo j)=
      z 1*readC l z (blockX j)+z 5*readC l z (blockS j)+
      z 10*readC l z (blockR j)+(z 4-2*z 3)*readC l z (blockM j) := by
  fin_cases j
  · exact compensate0 l z
  · exact compensate1 l z
  exact compensate2 l z

#print axioms lo
#print axioms hi
#print axioms readC
#print axioms J
#print axioms intercept0
#print axioms coeff4
#print axioms coeff5
#print axioms coeff6
#print axioms coeff7
#print axioms M0
#print axioms M1
#print axioms M2
#print axioms compensate0
#print axioms compensate1
#print axioms compensate2
#print axioms compensate


end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31


/- The nonvanishing alternatives for the compensated c-pole row.
A discriminant test is used only in the chart without a second dilation. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.Balanced (Term Codes evalTerms termEval decode key_prod)
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 65000

open IsLocalRing
open MultiplicationBudget.BReflection.Balanced (ground ground_lift ground_small)


section
variable {K : Type} [Field K] [CharP K 31]

theorem cast31 {n : ℕ} (h : ¬31∣n) : (n:K)≠0 :=
  fun e=>h ((CharP.cast_eq_zero_iff K 31 n).mp e)

omit [CharP K 31] in
def CPrior (l : K) (z : Fin 11→K) : Prop :=
  (z 7≠0 ∨ z 8≠0) ∧
    ((l=1 ∧ (30*z 0-3)^2≠ -231) ∨ (l=0 ∧ z 7≠0))

theorem J_or_B {l : K} {z : Fin 11→K} (p : CPrior l z) :
    103680*z 8≠0 ∨ J l z≠0 := by
  have a : (103680:K)≠0 := cast31 (n:=103680) (by decide)
  have b : (6480:K)≠0 := cast31 (n:=6480) (by decide)
  by_cases e : z 8=0
  · right
    have w := p.1.resolve_right (not_not.mpr e)
    simpa [J,e] using mul_ne_zero b w
  exact .inl (mul_ne_zero a e)

theorem M_live {l : K} {z : Fin 11→K} (p : CPrior l z) (hx : z 1=0)
    (h0 : constantPart 1 l z 0=0) :
    ∃ i,readC l z (blockM i)≠0 := by
  by_contra! eq
  have h := eq 0
  have j := eq 1
  have k := eq 2
  have n : (2592:K)≠0 := cast31 (n:=2592) (by decide)
  have a : (6480:K)≠0 := cast31 (n:=6480) (by decide)
  have t : (20736:K)≠0 := cast31 (n:=20736) (by decide)
  rw [M0] at h
  rw [M1] at j
  have f := (mul_eq_zero.mp h).resolve_left n
  have g := (mul_eq_zero.mp j).resolve_left n
  rw [M2,f,g] at k
  rw [intercept0,f,g] at h0
  have b : z 8≠0 := by
    intro e
    have w := p.1.resolve_right (not_not.mpr e)
    exact mul_ne_zero a w (by simpa [e] using k)
  have q : 6480*20736*z 8*(15*z 0^2-3*z 0*l+4*l^2)=0 := by
    unfold leadB leadW at h0
    rw [hx] at h0
    linear_combination 6480*h0-(-1296*l+12960*z 0)*k
  have q0 := (mul_eq_zero.mp q).resolve_left (mul_ne_zero (mul_ne_zero a t) b)
  rcases p.2 with ⟨e,bad⟩|⟨e,w⟩
  · rw [e] at q0
    apply bad
    linear_combination 60*q0
  rw [e] at q0 k
  have d : z 0=0 := by
    have d2 : 15*z 0^2=0 := by simpa using q0
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp d2).resolve_left
      (cast31 (n:=15) (by decide)))
  exact mul_ne_zero a w (by simpa [d] using k)

#print axioms cast31
#print axioms CPrior
#print axioms J_or_B
#print axioms M_live
end

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31


/- Work in the valuation subring with the inverse pole v. Divisibility by
v provides all four auxiliary coordinates. The scalar 5184 is kept so that
no rational coefficient has to be interpreted when taking residues. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.Balanced (Term Codes evalTerms termEval decode key_prod)
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 65000

open IsLocalRing
open MultiplicationBudget.BReflection.Balanced (ground ground_lift ground_small)


section
variable {R : Type} [CommRing R]

def trim6 (l : R) (z : Fin 11→R) :=
  constantPart 1 l z 6+2*l*constantPart 1 l z 4
def trim7 (l : R) (z : Fin 11→R) :=
  constantPart 1 l z 7+2*constantPart 1 l z 6+2*z 8*constantPart 1 l z 5+
    (l+2*z 0)*constantPart 1 l z 4

structure CCleared (l v : R) (z : Fin 11→R) : Prop where
  nz : v≠0
  row : ∀ i,v*constantPart 1 l z i+coefficient 1 l z i=0

variable {l v : R} {z : Fin 11→R}

theorem CCleared.start [IsDomain R] (p : CCleared l v z) (i : Fin 11) (hi : i.val<4) :
    constantPart 1 l z i=0 := by
  have e := p.row i
  rw [plainC _ _ _ i hi,add_zero] at e
  exact (mul_eq_zero.mp e).resolve_left p.nz

theorem CCleared.part4 (p : CCleared l v z) :
    v*constantPart 1 l z 4=z 1*(103680*z 8) := by
  have e := p.row 4
  rw [coeff4] at e
  linear_combination e

theorem CCleared.part5 (p : CCleared l v z) :
    v*constantPart 1 l z 5+5184*z 5=0 := by
  have e := p.row 5
  rw [coeff5] at e
  exact e

theorem CCleared.part6 (p : CCleared l v z) :
    v*trim6 l z+5184*z 10=0 := by
  have e := p.row 6
  rw [coeff6] at e
  unfold trim6
  linear_combination e+2*l*p.part4

theorem CCleared.part7 [IsDomain R] (p : CCleared l v z) :
    v*trim7 l z+z 1*J l z=0 := by
  unfold trim7
  linear_combination p.row 7+2*p.row 6+2*z 8*p.row 5+(l+2*z 0)*p.row 4+
    p.start 0 (by decide)-coeff7 l z

theorem CCleared.part [IsDomain R] (p : CCleared l v z) (i : Fin 3) :
    v*constantPart 1 l z (hi i)+z 1*readC l z (blockX i)+z 5*readC l z (blockS i)+
      z 10*readC l z (blockR i)+(z 4-2*z 3)*readC l z (blockM i)=0 := by
  linear_combination p.row (hi i)+p.start (lo i) (by change i.val+1<4;omega)-compensate l z i

theorem readC_map {F : Type} [CommRing F] (φ : R→+*F) (l : R) (z : Fin 11→R)
    (p : List PowerTerm) : φ (readC l z p)=readC (φ l) (φ ∘ z) p := by
  rw [readC,read_map,pack_map,map_one,readC]

theorem J_map {F : Type} [CommRing F] (φ : R→+*F) (l : R) (z : Fin 11→R) :
    φ (J l z)=J (φ l) (φ ∘ z) := by
  simp only [J,Function.comp_apply,map_sub,map_add,map_mul,map_ofNat]

theorem CCleared.resolve [IsDomain R] [IsLocalRing R] [CharP (ResidueField R) 31]
    (p : CCleared l v z) (prior : CPrior (residue R l) (residue R ∘ z))
    (small : residue R v=0) :
    v ∣ z 1 ∧ v ∣ z 5 ∧ v ∣ z 10 ∧ v ∣ (z 4-2*z 3) := by
  let r := residue R
  have u5 : IsUnit (5184:R) := by
    rw [←residue_ne_zero_iff_isUnit,map_ofNat]
    exact cast31 (n:=5184) (by decide)
  have vs : v∣z 5 := by
    apply u5.dvd_mul_left.mp
    exact ⟨-constantPart 1 l z 5,by linear_combination p.part5⟩
  have vr : v∣z 10 := by
    apply u5.dvd_mul_left.mp
    exact ⟨-trim6 l z,by linear_combination p.part6⟩
  have vx : v∣z 1 := by
    rcases J_or_B prior with h|h
    · have ub : IsUnit (103680*z 8) := by
        rw [←residue_ne_zero_iff_isUnit,map_mul,map_ofNat]
        exact h
      exact ub.dvd_mul_right.mp ⟨constantPart 1 l z 4,p.part4.symm⟩
    have uj : IsUnit (J l z) := by
      rw [←residue_ne_zero_iff_isUnit,J_map]
      exact h
    exact uj.dvd_mul_right.mp ⟨-trim7 l z,by linear_combination p.part7⟩
  refine ⟨vx,vs,vr,?_⟩
  obtain ⟨β,hx⟩ := vx
  obtain ⟨s,hs⟩ := vs
  obtain ⟨d,hd⟩ := vr
  have q : r (z 1)=0 := by rw [hx,map_mul,show r v=0 from small,zero_mul]
  have e := congrArg r (p.start 0 (by decide))
  rw [constant_map,map_one,map_zero] at e
  obtain ⟨i,hLive⟩ := M_live prior q e
  have ui : IsUnit (readC l z (blockM i)) := by
    rw [←residue_ne_zero_iff_isUnit,readC_map]
    exact hLive
  apply ui.dvd_mul_right.mp
  refine ⟨-(constantPart 1 l z (hi i)+β*readC l z (blockX i)+s*readC l z (blockS i)+
    d*readC l z (blockR i)),?_⟩
  have a := p.part i
  rw [hx,hs,hd] at a
  linear_combination a
end

#print axioms trim6
#print axioms trim7
#print axioms CCleared.start
#print axioms CCleared.part4
#print axioms CCleared.part5
#print axioms CCleared.part6
#print axioms CCleared.part7
#print axioms CCleared.part
#print axioms readC_map
#print axioms J_map
#print axioms CCleared.resolve

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
