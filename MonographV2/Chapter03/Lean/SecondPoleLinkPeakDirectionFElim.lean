import SecondPoleLinkPeakDirectionFHeads

/- The determinant for c unbounded is formed before evaluating a leading
term. Splitting off x here is a polynomial identity, so the proof is valid
also when x vanishes exactly. -/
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

def astL : List PowerTerm := [⟨6480,3,0,0,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨259200,3,0,0,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨-311040,1,0,1,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨-155520,1,0,0,1,0,0,0,0,0,0,1,0,0⟩,
    ⟨7776,0,0,0,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨7776,1,0,0,0,0,0,0,0,0,0,0,1,0⟩]
#print axioms astL

def astX : List PowerTerm := [⟨5119469568,5,0,0,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨-18005483520,3,0,1,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨7659048960,1,0,2,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨671846400,2,0,0,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨-268738560,1,0,0,0,0,1,0,0,0,0,1,0,0⟩,
    ⟨-4031078400,8,0,0,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨-62347345920,6,0,1,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨120932352000,4,0,2,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨-48372940800,2,0,3,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨209952000,5,0,0,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨-335923200,3,0,1,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨-111974400,3,0,0,1,0,0,0,0,0,0,0,0,0⟩,
    ⟨16796160,2,0,0,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨-6942412800,3,0,0,1,0,0,0,0,0,0,1,0,0⟩,
    ⟨5509140480,1,0,1,1,0,0,0,0,0,0,1,0,0⟩,
    ⟨1101828096,1,0,0,2,0,0,0,0,0,0,1,0,0⟩,
    ⟨-268738560,0,0,1,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨-89579520,0,0,0,1,0,0,0,0,0,0,1,0,0⟩,
    ⟨223948800,3,0,0,0,0,0,0,0,0,0,0,1,0⟩,
    ⟨-268738560,1,0,1,0,0,0,0,0,0,0,0,1,0⟩,
    ⟨-89579520,1,0,0,1,0,0,0,0,0,0,0,1,0⟩,
    ⟨8957952,0,0,0,0,0,0,0,0,0,0,0,1,0⟩,
    ⟨-100776960,8,0,0,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨-1679616000,6,0,1,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨1007769600,4,0,2,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨-559872000,6,0,0,1,0,0,0,0,0,0,0,0,0⟩,
    ⟨671846400,4,0,1,1,0,0,0,0,0,0,0,0,0⟩,
    ⟨134369280,4,0,0,2,0,0,0,0,0,0,0,0,0⟩,
    ⟨-19976232960,6,0,0,1,0,0,0,0,0,0,1,0,0⟩,
    ⟨94058496000,4,0,1,1,0,0,0,0,0,0,1,0,0⟩,
    ⟨18811699200,4,0,0,2,0,0,0,0,0,0,1,0,0⟩,
    ⟨-56435097600,2,0,2,1,0,0,0,0,0,0,1,0,0⟩,
    ⟨-22574039040,2,0,1,2,0,0,0,0,0,0,1,0,0⟩,
    ⟨-3224862720,2,0,0,3,0,0,0,0,0,0,1,0,0⟩,
    ⟨-120932352,6,0,0,0,0,0,0,0,0,0,0,1,0⟩,
    ⟨-2015539200,4,0,1,0,0,0,0,0,0,0,0,1,0⟩,
    ⟨1209323520,2,0,2,0,0,0,0,0,0,0,0,1,0⟩,
    ⟨-671846400,4,0,0,1,0,0,0,0,0,0,0,1,0⟩,
    ⟨806215680,2,0,1,1,0,0,0,0,0,0,0,1,0⟩,
    ⟨161243136,2,0,0,2,0,0,0,0,0,0,0,1,0⟩]
#print axioms astX

def astS : List PowerTerm := [⟨-8398080,2,0,0,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨-94058496,2,0,0,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨214990848,0,0,1,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨-8957952,0,0,0,0,0,0,0,0,0,0,0,1,0⟩,
    ⟨33592320,5,0,0,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨67184640,3,0,1,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨1343692800,5,0,0,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨1074954240,3,0,1,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨-3224862720,1,0,2,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨-134369280,3,0,0,1,0,0,0,0,0,0,1,0,0⟩,
    ⟨-2418647040,1,0,1,1,0,0,0,0,0,0,1,0,0⟩,
    ⟨40310784,3,0,0,0,0,0,0,0,0,0,0,1,0⟩,
    ⟨80621568,1,0,1,0,0,0,0,0,0,0,0,1,0⟩,
    ⟨53747712,0,0,0,1,0,0,0,0,0,0,1,0,0⟩,
    ⟨16796160,3,0,0,1,0,0,0,0,0,0,0,0,0⟩,
    ⟨-403107840,1,0,0,2,0,0,0,0,0,0,1,0,0⟩,
    ⟨20155392,1,0,0,1,0,0,0,0,0,0,0,1,0⟩]
#print axioms astS

def astR : List PowerTerm := [⟨-44789760,3,0,0,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨134369280,1,0,1,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨-8957952,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨33592320,1,0,0,1,0,0,0,0,0,0,0,0,0⟩]
#print axioms astR

section
variable {K : Type} [CommRing K]
def readA (a : K) (z : Fin 11→K) (p : List PowerTerm) := readPoly (packed a 1 z) p
theorem slope4 (a : K) (z : Fin 11→K) : coefficient a 1 z 4= -103680*a*z 1*z 8 := by
  have e : slopeC (powers 4)=[⟨-103680,1,0,0,1,0,0,0,0,0,0,1,0,0⟩] := by decide +kernel
  rw [coefficient,e]
  norm_num [readPoly,upto,packed]
  ring
theorem slope5 (a : K) (z : Fin 11→K) : coefficient a 1 z 5= 5184*z 5 := by
  have e : slopeC (powers 5)=[⟨5184,0,0,0,0,0,0,0,1,0,0,0,0,0⟩] := by decide +kernel
  rw [coefficient,e]
  norm_num [readPoly,upto,packed]
theorem slope6 (a : K) (z : Fin 11→K) : coefficient a 1 z 6= 207360*a^2*z 1*z 8+5184*z 10 := by
  have e : slopeC (powers 6)=[⟨207360,2,1,0,1,0,0,0,0,0,0,1,0,0⟩,
    ⟨5184,0,0,0,0,0,0,0,0,0,0,0,0,1⟩] := by decide +kernel
  rw [coefficient,e]
  norm_num [readPoly,upto,packed]
  ring
theorem astL_eq (a : K) (z : Fin 11→K) (f : z 2=1) (w : z 7=1) :
    readA a z astL=7776*z 8*z 2+a*detSlope a 1 z := by
  norm_num [readA,readPoly,upto,packed,astL,detSlope,w,f]
  ring
theorem slope_decompose (a : K) (z : Fin 11→K) (f : z 2=1) (w : z 7=1) :
    2592*coefficient a 1 z 10-readA a z astL*coefficient a 1 z 8+
      2592*detThree a 1 z-readA a z astL*detOne a 1 z=
      z 1*readA a z astX+z 5*readA a z astS+z 10*readA a z astR := by
  have h8 : slopeC (powers 8)=[⟨8640,7,3,0,0,0,0,0,0,0,0,0,0,0⟩,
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
  have h10 : slopeC (powers 10)=[⟨1512,7,2,0,0,0,0,0,0,0,1,0,0,0⟩,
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
  rw [coefficient,coefficient,h10,h8]
  norm_num [readA,readPoly,upto,packed,astL,astX,astS,astR,detThree,detOne,f,w]
  ring
end

#print axioms readA
#print axioms slope4
#print axioms slope5
#print axioms slope6
#print axioms astL_eq
#print axioms slope_decompose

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

section
variable {K : Type} [Field K] (a : K) (z : Fin 11→K)

def combined (a : K) (z : Fin 11→K) :=
  5184*(2592*constantPart a 1 z 10-readA a z astL*constantPart a 1 z 8)-
    readA a z astS*constantPart a 1 z 5-
    readA a z astR*(constantPart a 1 z 6+2*a*constantPart a 1 z 4)

theorem pure_det (f : z 2=1) (w : z 7=1) (q : ∀ j,liftRow a 1 z j=0) :
    let y := clearVec 1 0 z
    20*a*z 8*combined a y+constantPart a 1 y 4*readA a y astX=0 := by
  let y := clearVec 1 0 z
  have e (j : Fin 11) : constantPart a 1 y j+z 6*coefficient a 1 y j=0 :=
    (separated a 1 z j).symm.trans (q j)
  have h4 := e 4
  have h5 := e 5
  have h6 := e 6
  rw [slope4] at h4
  rw [slope5] at h5
  rw [slope6] at h6
  have u := q 1
  have v := q 3
  rw [det_original_1,f] at u
  rw [det_original_3,←astL_eq a z f w] at v
  have h : 2592*detThree a 1 y-readA a y astL*detOne a 1 y=0 := by
    rw [astL_eq a y f w]
    change 2592*detThree a 1 z-(7776*z 8*z 2+a*detSlope a 1 z)*detOne a 1 z=0
    rw [←astL_eq a z f w]
    linear_combination 2592*v-readA a z astL*u
  have k : 2592*constantPart a 1 y 10-readA a y astL*constantPart a 1 y 8+
      z 6*(y 1*readA a y astX+y 5*readA a y astS+y 10*readA a y astR)=0 := by
    rw [←slope_decompose a y f w]
    linear_combination 2592*e 10-readA a y astL*e 8+z 6*h
  change 20*a*y 8*combined a y+constantPart a 1 y 4*readA a y astX=0
  unfold combined
  linear_combination 20*a*y 8*(5184*k-readA a y astS*h5-readA a y astR*(h6+2*a*h4))+
    readA a y astX*h4
end

def determinant {K : Type} [CommRing K] (x : Fin 13→K) (b : K) :=
  x 0*(40*b)*(5184*(103680*readPoly x (fixed 10)-
    readPoly x (shift true astL)*readPoly x (fixed 8))-
    readPoly x (shift true astS)*readPoly x (fixed 5)-
    readPoly x (shift true astR)*(readPoly x (fixed 6)+2*x 0*readPoly x (fixed 4)))+
    2*readPoly x (fixed 4)*readPoly x (shift true astX)

theorem det_exact {K : Type} [Field K] [CharZero K] (a : K) (z : Fin 11→K)
    (f : z 2=1) (w : z 7=1) (q : ∀ j,liftRow a 1 z j=0) :
    determinant (translated true a (clearVec 1 0 z)) (z 8)=0 := by
  let y := clearVec 1 0 z
  have val (p : List PowerTerm) (h : admissible p=true) :
      readPoly (translated true a y) (shift true p)=40*readA a y p :=
    shift_value true a y p h
  have e : 20*a*z 8*combined a y+constantPart a 1 y 4*readA a y astX=0 :=
    pure_det a z f w q
  change determinant (translated true a y) (z 8)=0
  simp only [determinant,f_fixed a y,val astL (by decide +kernel),val astS (by decide +kernel),
    val astR (by decide +kernel),val astX (by decide +kernel)]
  rw [show translated true a y 0=a by rfl]
  unfold combined at e
  linear_combination 3200*e

#print axioms combined
#print axioms pure_det
#print axioms determinant
#print axioms det_exact
end FCorner
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
