import FirstPeakPoleLayerFaces

/-! Scalar equations at the outside choice of the two scales. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Weighted
open MF25.ReflectionSixthPacket Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 65000

variable {K : Type} [Field K] [CharZero K] (w : ℕ → K) (unit : w 0=1)

def outsideP0 :=
    (-18)*w 1*w 3*w 3 +
    (4)*w 5 +
    (-18)*w 1*w 3*w 6 +
    (-3)*w 1*w 6*w 6

def outsideP0E := num (-18)*sym 0*sym 2*sym 2 +
    num (4)*sym 4 +
    num (-18)*sym 0*sym 2*sym 5 +
    num (-3)*sym 0*sym 5*sym 5

theorem readOutside0 : outsideP0E.read (adjust w)=outsideP0 w := by
  simp only [outsideP0E,Expr.read_mul,Expr.read_add,num_read,
    sym_read w 0 (by decide),
    sym_read w 2 (by decide),
    sym_read w 4 (by decide),
    sym_read w 5 (by decide)]
  norm_num [outsideP0]

theorem testOutside0 :
    Expr.agrees 0 (num 6*Expr.lit (clear (filter .outer .outer false 0))) outsideP0E=true := by
  decide +kernel

include unit in
theorem resultOutside0 : (6:K)*value w (filter .outer .outer false 0)=outsideP0 w := by
  have e := from_face w unit 6 _ _ (testOutside0)
  rw [readOutside0] at e
  rw [show algebraMap ℚ K 6=(6:K) by rw [map_ofNat]] at e
  exact e

def outsideP1 :=
    (-1)*w 1 +
    (6)*w 3*w 3 +
    (15)*w 3*w 6 +
    (-3)*w 4*w 6 +
    (5)*w 6*w 6 +
    (3)*w 8

def outsideP1E := num (-1)*sym 0 +
    num (6)*sym 2*sym 2 +
    num (15)*sym 2*sym 5 +
    num (-3)*sym 3*sym 5 +
    num (5)*sym 5*sym 5 +
    num (3)*sym 7

theorem readOutside1 : outsideP1E.read (adjust w)=outsideP1 w := by
  simp only [outsideP1E,Expr.read_mul,Expr.read_add,num_read,
    sym_read w 0 (by decide),
    sym_read w 2 (by decide),
    sym_read w 3 (by decide),
    sym_read w 5 (by decide),
    sym_read w 7 (by decide)]
  norm_num [outsideP1]

theorem testOutside1 :
    Expr.agrees 0 (num 3*Expr.lit (clear (filter .outer .outer false 1))) outsideP1E=true := by
  decide +kernel

include unit in
theorem resultOutside1 : (3:K)*value w (filter .outer .outer false 1)=outsideP1 w := by
  have e := from_face w unit 3 _ _ (testOutside1)
  rw [readOutside1] at e
  rw [show algebraMap ℚ K 3=(3:K) by rw [map_ofNat]] at e
  exact e

def outsideP2 :=
    (50)*w 2 +
    (-60)*w 1*w 3 +
    (-30)*w 3*w 3*w 3 +
    (-30)*w 1*w 6 +
    (-45)*w 3*w 3*w 6 +
    (-30)*w 3*w 6*w 6 +
    (-6)*w 6*w 6*w 6 +
    (-30)*w 6*w 10

def outsideP2E := num (50)*sym 1 +
    num (-60)*sym 0*sym 2 +
    num (-30)*sym 2*sym 2*sym 2 +
    num (-30)*sym 0*sym 5 +
    num (-45)*sym 2*sym 2*sym 5 +
    num (-30)*sym 2*sym 5*sym 5 +
    num (-6)*sym 5*sym 5*sym 5 +
    num (-30)*sym 5*sym 9

theorem readOutside2 : outsideP2E.read (adjust w)=outsideP2 w := by
  simp only [outsideP2E,Expr.read_mul,Expr.read_add,num_read,
    sym_read w 0 (by decide),
    sym_read w 1 (by decide),
    sym_read w 2 (by decide),
    sym_read w 5 (by decide),
    sym_read w 9 (by decide)]
  norm_num [outsideP2]

theorem testOutside2 :
    Expr.agrees 0 (num 30*Expr.lit (clear (filter .outer .outer false 2))) outsideP2E=true := by
  decide +kernel

include unit in
theorem resultOutside2 : (30:K)*value w (filter .outer .outer false 2)=outsideP2 w := by
  have e := from_face w unit 30 _ _ (testOutside2)
  rw [readOutside2] at e
  rw [show algebraMap ℚ K 30=(30:K) by rw [map_ofNat]] at e
  exact e

def outsideP3 :=
    (-5)*w 1 +
    (-15)*w 3*w 3 +
    (-15)*w 3*w 6 +
    (3)*w 4*w 6 +
    (-5)*w 6*w 6

def outsideP3E := num (-5)*sym 0 +
    num (-15)*sym 2*sym 2 +
    num (-15)*sym 2*sym 5 +
    num (3)*sym 3*sym 5 +
    num (-5)*sym 5*sym 5

theorem readOutside3 : outsideP3E.read (adjust w)=outsideP3 w := by
  simp only [outsideP3E,Expr.read_mul,Expr.read_add,num_read,
    sym_read w 0 (by decide),
    sym_read w 2 (by decide),
    sym_read w 3 (by decide),
    sym_read w 5 (by decide)]
  norm_num [outsideP3]

theorem testOutside3 :
    Expr.agrees 0 (num 15*Expr.lit (clear (filter .outer .outer false 3))) outsideP3E=true := by
  decide +kernel

include unit in
theorem resultOutside3 : (15:K)*value w (filter .outer .outer false 3)=outsideP3 w := by
  have e := from_face w unit 15 _ _ (testOutside3)
  rw [readOutside3] at e
  rw [show algebraMap ℚ K 15=(15:K) by rw [map_ofNat]] at e
  exact e

def outsideP6 :=
    (1)*w 1 +
    (-6)*w 3*w 3 +
    (-12)*w 3*w 4 +
    (-6)*w 7

def outsideP6E := num (1)*sym 0 +
    num (-6)*sym 2*sym 2 +
    num (-12)*sym 2*sym 3 +
    num (-6)*sym 6

theorem readOutside6 : outsideP6E.read (adjust w)=outsideP6 w := by
  simp only [outsideP6E,Expr.read_mul,Expr.read_add,num_read,
    sym_read w 0 (by decide),
    sym_read w 2 (by decide),
    sym_read w 3 (by decide),
    sym_read w 6 (by decide)]
  norm_num [outsideP6]

theorem testOutside6 :
    Expr.agrees 0 (num 3*Expr.lit (clear (filter .outer .outer false 6))) outsideP6E=true := by
  decide +kernel

include unit in
theorem resultOutside6 : (3:K)*value w (filter .outer .outer false 6)=outsideP6 w := by
  have e := from_face w unit 3 _ _ (testOutside6)
  rw [readOutside6] at e
  rw [show algebraMap ℚ K 3=(3:K) by rw [map_ofNat]] at e
  exact e

def outsideP8 :=
    (-10)*w 2 +
    (18)*w 1*w 3 +
    (18)*w 3*w 3*w 3 +
    (9)*w 1*w 6 +
    (108)*w 4*w 10

def outsideP8E := num (-10)*sym 1 +
    num (18)*sym 0*sym 2 +
    num (18)*sym 2*sym 2*sym 2 +
    num (9)*sym 0*sym 5 +
    num (108)*sym 3*sym 9

theorem readOutside8 : outsideP8E.read (adjust w)=outsideP8 w := by
  simp only [outsideP8E,Expr.read_mul,Expr.read_add,num_read,
    sym_read w 0 (by decide),
    sym_read w 1 (by decide),
    sym_read w 2 (by decide),
    sym_read w 3 (by decide),
    sym_read w 5 (by decide),
    sym_read w 9 (by decide)]
  norm_num [outsideP8]

theorem testOutside8 :
    Expr.agrees 0 (num 54*Expr.lit (clear (filter .outer .outer false 8))) outsideP8E=true := by
  decide +kernel

include unit in
theorem resultOutside8 : (54:K)*value w (filter .outer .outer false 8)=outsideP8 w := by
  have e := from_face w unit 54 _ _ (testOutside8)
  rw [readOutside8] at e
  rw [show algebraMap ℚ K 54=(54:K) by rw [map_ofNat]] at e
  exact e

def outsideP11 :=
    (2)*w 1 +
    (39)*w 3*w 3 +
    (54)*w 3*w 4 +
    (-30)*w 10

def outsideP11E := num (2)*sym 0 +
    num (39)*sym 2*sym 2 +
    num (54)*sym 2*sym 3 +
    num (-30)*sym 9

theorem readOutside11 : outsideP11E.read (adjust w)=outsideP11 w := by
  simp only [outsideP11E,Expr.read_mul,Expr.read_add,num_read,
    sym_read w 0 (by decide),
    sym_read w 2 (by decide),
    sym_read w 3 (by decide),
    sym_read w 9 (by decide)]
  norm_num [outsideP11]

theorem testOutside11 :
    Expr.agrees 0 (num 162*Expr.lit (clear (filter .outer .outer false 11))) outsideP11E=true := by
  decide +kernel

include unit in
theorem resultOutside11 : (162:K)*value w (filter .outer .outer false 11)=outsideP11 w := by
  have e := from_face w unit 162 _ _ (testOutside11)
  rw [readOutside11] at e
  rw [show algebraMap ℚ K 162=(162:K) by rw [map_ofNat]] at e
  exact e

def outsideP12 :=
    (-1)*w 1

def outsideP12E := num (-1)*sym 0

theorem readOutside12 : outsideP12E.read (adjust w)=outsideP12 w := by
  simp only [outsideP12E,Expr.read_mul,num_read,
    sym_read w 0 (by decide)]
  norm_num [outsideP12]

theorem testOutside12 :
    Expr.agrees 0 (num 1*Expr.lit (clear (filter .outer .outer false 12))) outsideP12E=true := by
  decide +kernel

include unit in
theorem resultOutside12 : (1:K)*value w (filter .outer .outer false 12)=outsideP12 w := by
  have e := from_face w unit 1 _ _ (testOutside12)
  rw [readOutside12] at e
  rw [show algebraMap ℚ K 1=(1:K) by rw [map_one]] at e
  exact e

def outsideP15 :=
    (-15)*w 3 +
    (3)*w 4 +
    (-5)*w 6

def outsideP15E := num (-15)*sym 2 +
    num (3)*sym 3 +
    num (-5)*sym 5

theorem readOutside15 : outsideP15E.read (adjust w)=outsideP15 w := by
  simp only [outsideP15E,Expr.read_mul,Expr.read_add,num_read,
    sym_read w 2 (by decide),
    sym_read w 3 (by decide),
    sym_read w 5 (by decide)]
  norm_num [outsideP15]

theorem testOutside15 :
    Expr.agrees 0 (num 15*Expr.lit (clear (filter .outer .outer false 15))) outsideP15E=true := by
  decide +kernel

include unit in
theorem resultOutside15 : (15:K)*value w (filter .outer .outer false 15)=outsideP15 w := by
  have e := from_face w unit 15 _ _ (testOutside15)
  rw [readOutside15] at e
  rw [show algebraMap ℚ K 15=(15:K) by rw [map_ofNat]] at e
  exact e


#print axioms resultOutside0
#print axioms resultOutside1
#print axioms resultOutside2
#print axioms resultOutside3
#print axioms resultOutside6
#print axioms resultOutside8
#print axioms resultOutside11
#print axioms resultOutside12
#print axioms resultOutside15
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Weighted

/-! Scalar equations at the higher choice of the two scales. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Weighted
open MF25.ReflectionSixthPacket Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 65000

variable {K : Type} [Field K] [CharZero K] (w : ℕ → K) (unit : w 0=1)

def higherP0 :=
    (2)*w 5

def higherP0E := num (2)*sym 4

theorem readHigher0 : higherP0E.read (adjust w)=higherP0 w := by
  simp only [higherP0E,Expr.read_mul,num_read,
    sym_read w 4 (by decide)]
  norm_num [higherP0]

theorem testHigher0 :
    Expr.agrees 0 (num 3*Expr.lit (clear (filter .meeting .outer true 0))) higherP0E=true := by
  decide +kernel

include unit in
theorem resultHigher0 : (3:K)*value w (filter .meeting .outer true 0)=higherP0 w := by
  have e := from_face w unit 3 _ _ (testHigher0)
  rw [readHigher0] at e
  rw [show algebraMap ℚ K 3=(3:K) by rw [map_ofNat]] at e
  exact e

theorem testHigher1 :
    Expr.agrees 0 (num 3*Expr.lit (clear (filter .meeting .outer true 1))) outsideP1E=true := by
  decide +kernel

include unit in
theorem resultHigher1 : (3:K)*value w (filter .meeting .outer true 1)=outsideP1 w := by
  have e := from_face w unit 3 _ _ (testHigher1)
  rw [readOutside1] at e
  rw [show algebraMap ℚ K 3=(3:K) by rw [map_ofNat]] at e
  exact e

theorem testHigher2 :
    Expr.agrees 0 (num 30*Expr.lit (clear (filter .meeting .outer true 2))) outsideP2E=true := by
  decide +kernel

include unit in
theorem resultHigher2 : (30:K)*value w (filter .meeting .outer true 2)=outsideP2 w := by
  have e := from_face w unit 30 _ _ (testHigher2)
  rw [readOutside2] at e
  rw [show algebraMap ℚ K 30=(30:K) by rw [map_ofNat]] at e
  exact e

theorem testHigher3 :
    Expr.agrees 0 (num 15*Expr.lit (clear (filter .meeting .outer true 3))) outsideP3E=true := by
  decide +kernel

include unit in
theorem resultHigher3 : (15:K)*value w (filter .meeting .outer true 3)=outsideP3 w := by
  have e := from_face w unit 15 _ _ (testHigher3)
  rw [readOutside3] at e
  rw [show algebraMap ℚ K 15=(15:K) by rw [map_ofNat]] at e
  exact e

theorem testHigher6 :
    Expr.agrees 0 (num 3*Expr.lit (clear (filter .meeting .outer true 6))) outsideP6E=true := by
  decide +kernel

include unit in
theorem resultHigher6 : (3:K)*value w (filter .meeting .outer true 6)=outsideP6 w := by
  have e := from_face w unit 3 _ _ (testHigher6)
  rw [readOutside6] at e
  rw [show algebraMap ℚ K 3=(3:K) by rw [map_ofNat]] at e
  exact e

def higherP9 :=
    (240)*w 5 +
    (40)*w 11*w 11 +
    (-40)*w 11*w 12 +
    (-5)*w 12*w 12 +
    (-48)*w 13 +
    (60)*w 14

def higherP9E := num (240)*sym 4 +
    num (40)*sym 10*sym 10 +
    num (-40)*sym 10*sym 11 +
    num (-5)*sym 11*sym 11 +
    num (-48)*sym 12 +
    num (60)*sym 13

theorem readHigher9 : higherP9E.read (adjust w)=higherP9 w := by
  simp only [higherP9E,Expr.read_mul,Expr.read_add,num_read,
    sym_read w 4 (by decide),
    sym_read w 10 (by decide),
    sym_read w 11 (by decide),
    sym_read w 12 (by decide),
    sym_read w 13 (by decide)]
  norm_num [higherP9]

theorem testHigher9 :
    Expr.agrees 0 (num 4860*Expr.lit (clear (filter .meeting .outer true 9))) higherP9E=true := by
  decide +kernel

include unit in
theorem resultHigher9 : (4860:K)*value w (filter .meeting .outer true 9)=higherP9 w := by
  have e := from_face w unit 4860 _ _ (testHigher9)
  rw [readHigher9] at e
  rw [show algebraMap ℚ K 4860=(4860:K) by rw [map_ofNat]] at e
  exact e

theorem testHigher12 :
    Expr.agrees 0 (num 1*Expr.lit (clear (filter .meeting .outer true 12))) outsideP12E=true := by
  decide +kernel

include unit in
theorem resultHigher12 : (1:K)*value w (filter .meeting .outer true 12)=outsideP12 w := by
  have e := from_face w unit 1 _ _ (testHigher12)
  rw [readOutside12] at e
  rw [show algebraMap ℚ K 1=(1:K) by rw [map_one]] at e
  exact e

theorem testHigher15 :
    Expr.agrees 0 (num 15*Expr.lit (clear (filter .meeting .outer true 15))) outsideP15E=true := by
  decide +kernel

include unit in
theorem resultHigher15 : (15:K)*value w (filter .meeting .outer true 15)=outsideP15 w := by
  have e := from_face w unit 15 _ _ (testHigher15)
  rw [readOutside15] at e
  rw [show algebraMap ℚ K 15=(15:K) by rw [map_ofNat]] at e
  exact e


#print axioms resultHigher0
#print axioms resultHigher1
#print axioms resultHigher2
#print axioms resultHigher3
#print axioms resultHigher6
#print axioms resultHigher9
#print axioms resultHigher12
#print axioms resultHigher15
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Weighted

/-! Scalar equations at the joint choice of the two scales. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Weighted
open MF25.ReflectionSixthPacket Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 65000

variable {K : Type} [Field K] [CharZero K] (w : ℕ → K) (unit : w 0=1)

theorem testJoint0 :
    Expr.agrees 0 (num 3*Expr.lit (clear (filter .meeting .outer false 0))) higherP0E=true := by
  decide +kernel

include unit in
theorem resultJoint0 : (3:K)*value w (filter .meeting .outer false 0)=higherP0 w := by
  have e := from_face w unit 3 _ _ (testJoint0)
  rw [readHigher0] at e
  rw [show algebraMap ℚ K 3=(3:K) by rw [map_ofNat]] at e
  exact e

theorem testJoint1 :
    Expr.agrees 0 (num 3*Expr.lit (clear (filter .meeting .outer false 1))) outsideP1E=true := by
  decide +kernel

include unit in
theorem resultJoint1 : (3:K)*value w (filter .meeting .outer false 1)=outsideP1 w := by
  have e := from_face w unit 3 _ _ (testJoint1)
  rw [readOutside1] at e
  rw [show algebraMap ℚ K 3=(3:K) by rw [map_ofNat]] at e
  exact e

theorem testJoint3 :
    Expr.agrees 0 (num 15*Expr.lit (clear (filter .meeting .outer false 3))) outsideP3E=true := by
  decide +kernel

include unit in
theorem resultJoint3 : (15:K)*value w (filter .meeting .outer false 3)=outsideP3 w := by
  have e := from_face w unit 15 _ _ (testJoint3)
  rw [readOutside3] at e
  rw [show algebraMap ℚ K 15=(15:K) by rw [map_ofNat]] at e
  exact e

theorem testJoint6 :
    Expr.agrees 0 (num 3*Expr.lit (clear (filter .meeting .outer false 6))) outsideP6E=true := by
  decide +kernel

include unit in
theorem resultJoint6 : (3:K)*value w (filter .meeting .outer false 6)=outsideP6 w := by
  have e := from_face w unit 3 _ _ (testJoint6)
  rw [readOutside6] at e
  rw [show algebraMap ℚ K 3=(3:K) by rw [map_ofNat]] at e
  exact e

theorem testJoint9 :
    Expr.agrees 0 (num 4860*Expr.lit (clear (filter .meeting .outer false 9))) higherP9E=true := by
  decide +kernel

include unit in
theorem resultJoint9 : (4860:K)*value w (filter .meeting .outer false 9)=higherP9 w := by
  have e := from_face w unit 4860 _ _ (testJoint9)
  rw [readHigher9] at e
  rw [show algebraMap ℚ K 4860=(4860:K) by rw [map_ofNat]] at e
  exact e

theorem testJoint12 :
    Expr.agrees 0 (num 1*Expr.lit (clear (filter .meeting .outer false 12))) outsideP12E=true := by
  decide +kernel

include unit in
theorem resultJoint12 : (1:K)*value w (filter .meeting .outer false 12)=outsideP12 w := by
  have e := from_face w unit 1 _ _ (testJoint12)
  rw [readOutside12] at e
  rw [show algebraMap ℚ K 1=(1:K) by rw [map_one]] at e
  exact e

theorem testJoint15 :
    Expr.agrees 0 (num 15*Expr.lit (clear (filter .meeting .outer false 15))) outsideP15E=true := by
  decide +kernel

include unit in
theorem resultJoint15 : (15:K)*value w (filter .meeting .outer false 15)=outsideP15 w := by
  have e := from_face w unit 15 _ _ (testJoint15)
  rw [readOutside15] at e
  rw [show algebraMap ℚ K 15=(15:K) by rw [map_ofNat]] at e
  exact e


#print axioms resultJoint0
#print axioms resultJoint1
#print axioms resultJoint3
#print axioms resultJoint6
#print axioms resultJoint9
#print axioms resultJoint12
#print axioms resultJoint15
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Weighted

/-! Scalar equations at the lower choice of the two scales. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Weighted
open MF25.ReflectionSixthPacket Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 65000

variable {K : Type} [Field K] [CharZero K] (w : ℕ → K) (unit : w 0=1)

theorem testLower0 :
    Expr.agrees 0 (num 3*Expr.lit (clear (filter .inner .meeting true 0))) higherP0E=true := by
  decide +kernel

include unit in
theorem resultLower0 : (3:K)*value w (filter .inner .meeting true 0)=higherP0 w := by
  have e := from_face w unit 3 _ _ (testLower0)
  rw [readHigher0] at e
  rw [show algebraMap ℚ K 3=(3:K) by rw [map_ofNat]] at e
  exact e

theorem testLower1 :
    Expr.agrees 0 (num 3*Expr.lit (clear (filter .inner .meeting true 1))) outsideP1E=true := by
  decide +kernel

include unit in
theorem resultLower1 : (3:K)*value w (filter .inner .meeting true 1)=outsideP1 w := by
  have e := from_face w unit 3 _ _ (testLower1)
  rw [readOutside1] at e
  rw [show algebraMap ℚ K 3=(3:K) by rw [map_ofNat]] at e
  exact e

theorem testLower3 :
    Expr.agrees 0 (num 15*Expr.lit (clear (filter .inner .meeting true 3))) outsideP3E=true := by
  decide +kernel

include unit in
theorem resultLower3 : (15:K)*value w (filter .inner .meeting true 3)=outsideP3 w := by
  have e := from_face w unit 15 _ _ (testLower3)
  rw [readOutside3] at e
  rw [show algebraMap ℚ K 15=(15:K) by rw [map_ofNat]] at e
  exact e

theorem testLower6 :
    Expr.agrees 0 (num 3*Expr.lit (clear (filter .inner .meeting true 6))) outsideP6E=true := by
  decide +kernel

include unit in
theorem resultLower6 : (3:K)*value w (filter .inner .meeting true 6)=outsideP6 w := by
  have e := from_face w unit 3 _ _ (testLower6)
  rw [readOutside6] at e
  rw [show algebraMap ℚ K 3=(3:K) by rw [map_ofNat]] at e
  exact e

theorem testLower9 :
    Expr.agrees 0 (num 4860*Expr.lit (clear (filter .inner .meeting true 9))) higherP9E=true := by
  decide +kernel

include unit in
theorem resultLower9 : (4860:K)*value w (filter .inner .meeting true 9)=higherP9 w := by
  have e := from_face w unit 4860 _ _ (testLower9)
  rw [readHigher9] at e
  rw [show algebraMap ℚ K 4860=(4860:K) by rw [map_ofNat]] at e
  exact e

theorem testLower12 :
    Expr.agrees 0 (num 1*Expr.lit (clear (filter .inner .meeting true 12))) outsideP12E=true := by
  decide +kernel

include unit in
theorem resultLower12 : (1:K)*value w (filter .inner .meeting true 12)=outsideP12 w := by
  have e := from_face w unit 1 _ _ (testLower12)
  rw [readOutside12] at e
  rw [show algebraMap ℚ K 1=(1:K) by rw [map_one]] at e
  exact e

theorem testLower15 :
    Expr.agrees 0 (num 15*Expr.lit (clear (filter .inner .meeting true 15))) outsideP15E=true := by
  decide +kernel

include unit in
theorem resultLower15 : (15:K)*value w (filter .inner .meeting true 15)=outsideP15 w := by
  have e := from_face w unit 15 _ _ (testLower15)
  rw [readOutside15] at e
  rw [show algebraMap ℚ K 15=(15:K) by rw [map_ofNat]] at e
  exact e


#print axioms resultLower0
#print axioms resultLower1
#print axioms resultLower3
#print axioms resultLower6
#print axioms resultLower9
#print axioms resultLower12
#print axioms resultLower15
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Weighted

/-! Scalar consequences of the first threshold. The common pivot may vanish and no division by it is used. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Weighted
open MF25.ReflectionSixthPacket Source.Calc RatJet
open MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 4600000
set_option maxRecDepth 48000
variable {F : Type} [Field F] [CharZero F]
structure Base (w : ℕ → F) (z : Fin 16 → F) : Prop where
  one : w 0=1
  q0 : z 0=0
  q1 : z 1=0
  q2 : z 2=0
  q3 : z 3=0
  shift : w 4=0
  linear : w 10=0
  sixth : z 6=0

structure Outer (w : ℕ → F) (z : Fin 16 → F) : Prop extends Base w z where
  left : w 6*z 12=0
  right : w 6*z 15=0
  minor : z 8*z 15-z 11*z 12=0

def allZero (w : ℕ → F) :=
  w 1=0 ∧ w 2=0 ∧ w 3=0 ∧ w 4=0 ∧ w 5=0 ∧ w 6=0 ∧ w 7=0 ∧ w 8=0 ∧ w 10=0

theorem zero_pair (w : ℕ → F) (s : w 4=0) (e : outsideP3 w=0)
    (a : outsideP12 w=0) (b : outsideP15 w=0) :
    w 1=0 ∧ w 3=0 ∧ w 6=0 := by
  unfold outsideP12 at a
  unfold outsideP15 at b
  unfold outsideP3 at e
  have h : w 1=0 := by linear_combination -a
  have x : w 6= -3*w 3 := by rw [s] at b;linear_combination -b/5
  rw [s,h,x] at e
  have d := eq_zero_of_pow_eq_zero (show w 3^2=0 by linear_combination -e/15)
  exact ⟨h,d,by rw [x,d,mul_zero]⟩

theorem eliminate (w : ℕ → F) (z : Fin 16 → F) (m : Outer w z)
    (h : ∀ i, z i=value w (filter .outer .outer false i)) :
    allZero w := by
  have e0 : outsideP0 w=0 := (resultOutside0 w m.one).symm.trans (by rw [←h,m.q0,mul_zero])
  have e1 : outsideP1 w=0 := (resultOutside1 w m.one).symm.trans (by rw [←h,m.q1,mul_zero])
  have e2 : outsideP2 w=0 := (resultOutside2 w m.one).symm.trans (by rw [←h,m.q2,mul_zero])
  have e3 : outsideP3 w=0 := (resultOutside3 w m.one).symm.trans (by rw [←h,m.q3,mul_zero])
  have e6 : outsideP6 w=0 := (resultOutside6 w m.one).symm.trans (by rw [←h,m.sixth,mul_zero])
  have p8 := (resultOutside8 w m.one).symm
  have p11 := (resultOutside11 w m.one).symm
  have p12 := (resultOutside12 w m.one).symm
  have p15 := (resultOutside15 w m.one).symm
  rw [←h] at p8 p11 p12 p15
  have x : w 6=0 := by
    by_contra k
    exact k (zero_pair w m.shift e3 (by rw [p12,(mul_eq_zero.mp m.left).resolve_left k,mul_zero])
      (by rw [p15,(mul_eq_zero.mp m.right).resolve_left k,mul_zero])).2.2
  unfold outsideP0 at e0
  unfold outsideP1 at e1
  unfold outsideP2 at e2
  unfold outsideP3 at e3
  unfold outsideP6 at e6
  unfold outsideP8 at p8
  unfold outsideP11 at p11
  unfold outsideP12 at p12
  unfold outsideP15 at p15
  have a : w 1= -3*w 3^2 := by rw [x] at e3;linear_combination -e3/5
  have b : w 2= -3*w 3^3 := by rw [x,a] at e2;linear_combination e2/50
  have e8 : z 8= -w 3^3/9 := by rw [m.shift,x,b,a] at p8;linear_combination -p8/54
  have e11 : z 11=11*w 3^2/54 := by rw [m.shift,m.linear,a] at p11;linear_combination -p11/162
  have e12 : z 12=3*w 3^2 := by rw [a] at p12;linear_combination -p12
  have e15 : z 15= -w 3 := by rw [m.shift,x] at p15;linear_combination -p15/15
  have minor := m.minor
  rw [e8,e11,e12,e15] at minor
  have d : w 3=0 := eq_zero_of_pow_eq_zero (show w 3^4=0 by linear_combination -2*minor)
  have ha : w 1=0 := by rw [a,d];ring
  have hb : w 2=0 := by rw [b,d];ring
  rw [d,x,ha] at e0 e1
  rw [d,ha] at e6
  exact ⟨ha,hb,d,m.shift,by linear_combination e0/4,x,by linear_combination -e6/6,
    by linear_combination e1/3,m.linear⟩

#print axioms zero_pair
#print axioms eliminate
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Weighted
