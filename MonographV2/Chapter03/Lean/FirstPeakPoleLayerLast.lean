import FirstPeakPoleLayerLeading

/-! Scalar equations at the last choice of the two scales. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Weighted
open MF25.ReflectionSixthPacket Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 65000

variable {K : Type} [Field K] [CharZero K] (w : ℕ → K) (unit : w 0=1)

theorem testLast0 :
    Expr.agrees 0 (num 3*Expr.lit (clear (filter .inner .meeting false 0))) higherP0E=true := by
  decide +kernel

include unit in
theorem resultLast0 : (3:K)*value w (filter .inner .meeting false 0)=higherP0 w := by
  have e := from_face w unit 3 _ _ (testLast0)
  rw [readHigher0] at e
  rw [show algebraMap ℚ K 3=(3:K) by rw [map_ofNat]] at e
  exact e

def lastP2 :=
    (3375)*w 2 +
    (450)*w 5*w 11 +
    (-700)*w 11*w 11*w 11 +
    (-225)*w 5*w 12 +
    (1050)*w 11*w 11*w 12 +
    (-300)*w 11*w 12*w 12 +
    (-25)*w 12*w 12*w 12 +
    (1260)*w 11*w 13 +
    (-900)*w 12*w 13 +
    (-900)*w 11*w 14 +
    (450)*w 12*w 14 +
    (-540)*w 15 +
    (162)*w 16*w 16 +
    (675)*w 18

def lastP2E := num (3375)*sym 1 +
    num (450)*sym 4*sym 10 +
    num (-700)*sym 10*sym 10*sym 10 +
    num (-225)*sym 4*sym 11 +
    num (1050)*sym 10*sym 10*sym 11 +
    num (-300)*sym 10*sym 11*sym 11 +
    num (-25)*sym 11*sym 11*sym 11 +
    num (1260)*sym 10*sym 12 +
    num (-900)*sym 11*sym 12 +
    num (-900)*sym 10*sym 13 +
    num (450)*sym 11*sym 13 +
    num (-540)*sym 14 +
    num (162)*sym 15*sym 15 +
    num (675)*sym 17

theorem readLast2 : lastP2E.read (adjust w)=lastP2 w := by
  simp only [lastP2E,Expr.read_mul,Expr.read_add,num_read,
    sym_read w 1 (by decide),
    sym_read w 4 (by decide),
    sym_read w 10 (by decide),
    sym_read w 11 (by decide),
    sym_read w 12 (by decide),
    sym_read w 13 (by decide),
    sym_read w 14 (by decide),
    sym_read w 15 (by decide),
    sym_read w 17 (by decide)]
  norm_num [lastP2]

theorem testLast2 :
    Expr.agrees 0 (num 2025*Expr.lit (clear (filter .inner .meeting false 2))) lastP2E=true := by
  decide +kernel

include unit in
theorem resultLast2 : (2025:K)*value w (filter .inner .meeting false 2)=lastP2 w := by
  have e := from_face w unit 2025 _ _ (testLast2)
  rw [readLast2] at e
  rw [show algebraMap ℚ K 2025=(2025:K) by rw [map_ofNat]] at e
  exact e

def lastP3 :=
    (-450)*w 1 +
    (-1350)*w 3*w 3 +
    (2700)*w 3*w 5 +
    (-1350)*w 3*w 6 +
    (270)*w 4*w 6 +
    (1800)*w 5*w 6 +
    (-450)*w 6*w 6 +
    (-5250)*w 2*w 11 +
    (-300)*w 3*w 11*w 11 +
    (-600)*w 5*w 11*w 11 +
    (-150)*w 6*w 11*w 11 +
    (800)*w 11*w 11*w 11*w 11 +
    (6000)*w 2*w 12 +
    (-600)*w 3*w 11*w 12 +
    (1500)*w 5*w 11*w 12 +
    (-300)*w 6*w 11*w 12 +
    (-1700)*w 11*w 11*w 11*w 12 +
    (600)*w 3*w 12*w 12 +
    (-600)*w 5*w 12*w 12 +
    (300)*w 6*w 12*w 12 +
    (950)*w 11*w 11*w 12*w 12 +
    (-75)*w 12*w 12*w 12*w 12 +
    (1800)*w 3*w 13 +
    (-900)*w 5*w 13 +
    (900)*w 6*w 13 +
    (-1760)*w 11*w 11*w 13 +
    (2900)*w 11*w 12*w 13 +
    (-1100)*w 12*w 12*w 13 +
    (-180)*w 13*w 13 +
    (-900)*w 3*w 14 +
    (-450)*w 6*w 14 +
    (1000)*w 11*w 11*w 14 +
    (-1300)*w 11*w 12*w 14 +
    (400)*w 12*w 12*w 14 +
    (1080)*w 11*w 15 +
    (-900)*w 12*w 15 +
    (-432)*w 11*w 16*w 16 +
    (486)*w 12*w 16*w 16 +
    (-360)*w 17 +
    (-900)*w 11*w 18 +
    (675)*w 12*w 18 +
    (450)*w 20

def lastP3E := num (-450)*sym 0 +
    num (-1350)*sym 2*sym 2 +
    num (2700)*sym 2*sym 4 +
    num (-1350)*sym 2*sym 5 +
    num (270)*sym 3*sym 5 +
    num (1800)*sym 4*sym 5 +
    num (-450)*sym 5*sym 5 +
    num (-5250)*sym 1*sym 10 +
    num (-300)*sym 2*sym 10*sym 10 +
    num (-600)*sym 4*sym 10*sym 10 +
    num (-150)*sym 5*sym 10*sym 10 +
    num (800)*sym 10*sym 10*sym 10*sym 10 +
    num (6000)*sym 1*sym 11 +
    num (-600)*sym 2*sym 10*sym 11 +
    num (1500)*sym 4*sym 10*sym 11 +
    num (-300)*sym 5*sym 10*sym 11 +
    num (-1700)*sym 10*sym 10*sym 10*sym 11 +
    num (600)*sym 2*sym 11*sym 11 +
    num (-600)*sym 4*sym 11*sym 11 +
    num (300)*sym 5*sym 11*sym 11 +
    num (950)*sym 10*sym 10*sym 11*sym 11 +
    num (-75)*sym 11*sym 11*sym 11*sym 11 +
    num (1800)*sym 2*sym 12 +
    num (-900)*sym 4*sym 12 +
    num (900)*sym 5*sym 12 +
    num (-1760)*sym 10*sym 10*sym 12 +
    num (2900)*sym 10*sym 11*sym 12 +
    num (-1100)*sym 11*sym 11*sym 12 +
    num (-180)*sym 12*sym 12 +
    num (-900)*sym 2*sym 13 +
    num (-450)*sym 5*sym 13 +
    num (1000)*sym 10*sym 10*sym 13 +
    num (-1300)*sym 10*sym 11*sym 13 +
    num (400)*sym 11*sym 11*sym 13 +
    num (1080)*sym 10*sym 14 +
    num (-900)*sym 11*sym 14 +
    num (-432)*sym 10*sym 15*sym 15 +
    num (486)*sym 11*sym 15*sym 15 +
    num (-360)*sym 16 +
    num (-900)*sym 10*sym 17 +
    num (675)*sym 11*sym 17 +
    num (450)*sym 19

theorem readLast3 : lastP3E.read (adjust w)=lastP3 w := by
  simp only [lastP3E,Expr.read_mul,Expr.read_add,num_read,
    sym_read w 0 (by decide),
    sym_read w 1 (by decide),
    sym_read w 2 (by decide),
    sym_read w 3 (by decide),
    sym_read w 4 (by decide),
    sym_read w 5 (by decide),
    sym_read w 10 (by decide),
    sym_read w 11 (by decide),
    sym_read w 12 (by decide),
    sym_read w 13 (by decide),
    sym_read w 14 (by decide),
    sym_read w 15 (by decide),
    sym_read w 16 (by decide),
    sym_read w 17 (by decide),
    sym_read w 19 (by decide)]
  norm_num [lastP3]

theorem testLast3 :
    Expr.agrees 0 (num 1350*Expr.lit (clear (filter .inner .meeting false 3))) lastP3E=true := by
  decide +kernel

include unit in
theorem resultLast3 : (1350:K)*value w (filter .inner .meeting false 3)=lastP3 w := by
  have e := from_face w unit 1350 _ _ (testLast3)
  rw [readLast3] at e
  rw [show algebraMap ℚ K 1350=(1350:K) by rw [map_ofNat]] at e
  exact e

def lastP8 :=
    (-2250)*w 2 +
    (700)*w 11*w 11*w 11 +
    (-1050)*w 11*w 11*w 12 +
    (300)*w 11*w 12*w 12 +
    (25)*w 12*w 12*w 12 +
    (-1260)*w 11*w 13 +
    (900)*w 12*w 13 +
    (900)*w 11*w 14 +
    (-450)*w 12*w 14 +
    (540)*w 15 +
    (-162)*w 16*w 16 +
    (-675)*w 18

def lastP8E := num (-2250)*sym 1 +
    num (700)*sym 10*sym 10*sym 10 +
    num (-1050)*sym 10*sym 10*sym 11 +
    num (300)*sym 10*sym 11*sym 11 +
    num (25)*sym 11*sym 11*sym 11 +
    num (-1260)*sym 10*sym 12 +
    num (900)*sym 11*sym 12 +
    num (900)*sym 10*sym 13 +
    num (-450)*sym 11*sym 13 +
    num (540)*sym 14 +
    num (-162)*sym 15*sym 15 +
    num (-675)*sym 17

theorem readLast8 : lastP8E.read (adjust w)=lastP8 w := by
  simp only [lastP8E,Expr.read_mul,Expr.read_add,num_read,
    sym_read w 1 (by decide),
    sym_read w 10 (by decide),
    sym_read w 11 (by decide),
    sym_read w 12 (by decide),
    sym_read w 13 (by decide),
    sym_read w 14 (by decide),
    sym_read w 15 (by decide),
    sym_read w 17 (by decide)]
  norm_num [lastP8]

theorem testLast8 :
    Expr.agrees 0 (num 12150*Expr.lit (clear (filter .inner .meeting false 8))) lastP8E=true := by
  decide +kernel

include unit in
theorem resultLast8 : (12150:K)*value w (filter .inner .meeting false 8)=lastP8 w := by
  have e := from_face w unit 12150 _ _ (testLast8)
  rw [readLast8] at e
  rw [show algebraMap ℚ K 12150=(12150:K) by rw [map_ofNat]] at e
  exact e

theorem testLast9 :
    Expr.agrees 0 (num 4860*Expr.lit (clear (filter .inner .meeting false 9))) higherP9E=true := by
  decide +kernel

include unit in
theorem resultLast9 : (4860:K)*value w (filter .inner .meeting false 9)=higherP9 w := by
  have e := from_face w unit 4860 _ _ (testLast9)
  rw [readHigher9] at e
  rw [show algebraMap ℚ K 4860=(4860:K) by rw [map_ofNat]] at e
  exact e

def lastP10 :=
    (3000)*w 2 +
    (800)*w 5*w 11 +
    (-800)*w 11*w 11*w 11 +
    (-400)*w 5*w 12 +
    (1200)*w 11*w 11*w 12 +
    (-350)*w 11*w 12*w 12 +
    (-25)*w 12*w 12*w 12 +
    (1520)*w 11*w 13 +
    (-1120)*w 12*w 13 +
    (-1000)*w 11*w 14 +
    (500)*w 12*w 14 +
    (-720)*w 15 +
    (216)*w 16*w 16 +
    (900)*w 18

def lastP10E := num (3000)*sym 1 +
    num (800)*sym 4*sym 10 +
    num (-800)*sym 10*sym 10*sym 10 +
    num (-400)*sym 4*sym 11 +
    num (1200)*sym 10*sym 10*sym 11 +
    num (-350)*sym 10*sym 11*sym 11 +
    num (-25)*sym 11*sym 11*sym 11 +
    num (1520)*sym 10*sym 12 +
    num (-1120)*sym 11*sym 12 +
    num (-1000)*sym 10*sym 13 +
    num (500)*sym 11*sym 13 +
    num (-720)*sym 14 +
    num (216)*sym 15*sym 15 +
    num (900)*sym 17

theorem readLast10 : lastP10E.read (adjust w)=lastP10 w := by
  simp only [lastP10E,Expr.read_mul,Expr.read_add,num_read,
    sym_read w 1 (by decide),
    sym_read w 4 (by decide),
    sym_read w 10 (by decide),
    sym_read w 11 (by decide),
    sym_read w 12 (by decide),
    sym_read w 13 (by decide),
    sym_read w 14 (by decide),
    sym_read w 15 (by decide),
    sym_read w 17 (by decide)]
  norm_num [lastP10]

theorem testLast10 :
    Expr.agrees 0 (num 48600*Expr.lit (clear (filter .inner .meeting false 10))) lastP10E=true := by
  decide +kernel

include unit in
theorem resultLast10 : (48600:K)*value w (filter .inner .meeting false 10)=lastP10 w := by
  have e := from_face w unit 48600 _ _ (testLast10)
  rw [readLast10] at e
  rw [show algebraMap ℚ K 48600=(48600:K) by rw [map_ofNat]] at e
  exact e

def lastP12 :=
    (-3)*w 1 +
    (-35)*w 2*w 11 +
    (40)*w 2*w 12

def lastP12E := num (-3)*sym 0 +
    num (-35)*sym 1*sym 10 +
    num (40)*sym 1*sym 11

theorem readLast12 : lastP12E.read (adjust w)=lastP12 w := by
  simp only [lastP12E,Expr.read_mul,Expr.read_add,num_read,
    sym_read w 0 (by decide),
    sym_read w 1 (by decide),
    sym_read w 10 (by decide),
    sym_read w 11 (by decide)]
  norm_num [lastP12]

theorem testLast12 :
    Expr.agrees 0 (num 3*Expr.lit (clear (filter .inner .meeting false 12))) lastP12E=true := by
  decide +kernel

include unit in
theorem resultLast12 : (3:K)*value w (filter .inner .meeting false 12)=lastP12 w := by
  have e := from_face w unit 3 _ _ (testLast12)
  rw [readLast12] at e
  rw [show algebraMap ℚ K 3=(3:K) by rw [map_ofNat]] at e
  exact e

def lastP13 :=
    (-700)*w 11*w 11*w 11 +
    (1050)*w 11*w 11*w 12 +
    (-300)*w 11*w 12*w 12 +
    (-25)*w 12*w 12*w 12 +
    (1260)*w 11*w 13 +
    (-900)*w 12*w 13 +
    (-900)*w 11*w 14 +
    (450)*w 12*w 14 +
    (-540)*w 15 +
    (162)*w 16*w 16 +
    (675)*w 18

def lastP13E := num (-700)*sym 10*sym 10*sym 10 +
    num (1050)*sym 10*sym 10*sym 11 +
    num (-300)*sym 10*sym 11*sym 11 +
    num (-25)*sym 11*sym 11*sym 11 +
    num (1260)*sym 10*sym 12 +
    num (-900)*sym 11*sym 12 +
    num (-900)*sym 10*sym 13 +
    num (450)*sym 11*sym 13 +
    num (-540)*sym 14 +
    num (162)*sym 15*sym 15 +
    num (675)*sym 17

theorem readLast13 : lastP13E.read (adjust w)=lastP13 w := by
  simp only [lastP13E,Expr.read_mul,Expr.read_add,num_read,
    sym_read w 10 (by decide),
    sym_read w 11 (by decide),
    sym_read w 12 (by decide),
    sym_read w 13 (by decide),
    sym_read w 14 (by decide),
    sym_read w 15 (by decide),
    sym_read w 17 (by decide)]
  norm_num [lastP13]

theorem testLast13 :
    Expr.agrees 0 (num 1350*Expr.lit (clear (filter .inner .meeting false 13))) lastP13E=true := by
  decide +kernel

include unit in
theorem resultLast13 : (1350:K)*value w (filter .inner .meeting false 13)=lastP13 w := by
  have e := from_face w unit 1350 _ _ (testLast13)
  rw [readLast13] at e
  rw [show algebraMap ℚ K 1350=(1350:K) by rw [map_ofNat]] at e
  exact e

def lastP14 :=
    (-1350)*w 1 +
    (-6075)*w 3*w 3 +
    (4050)*w 4*w 5 +
    (-4050)*w 3*w 6 +
    (-810)*w 6*w 6 +
    (-4050)*w 10 +
    (-15750)*w 2*w 11 +
    (-1350)*w 3*w 11*w 11 +
    (-450)*w 6*w 11*w 11 +
    (2900)*w 11*w 11*w 11*w 11 +
    (18000)*w 2*w 12 +
    (-2700)*w 3*w 11*w 12 +
    (-900)*w 6*w 11*w 12 +
    (-6250)*w 11*w 11*w 11*w 12 +
    (2700)*w 3*w 12*w 12 +
    (900)*w 6*w 12*w 12 +
    (3450)*w 11*w 11*w 12*w 12 +
    (125)*w 11*w 12*w 12*w 12 +
    (-325)*w 12*w 12*w 12*w 12 +
    (8100)*w 3*w 13 +
    (2700)*w 6*w 13 +
    (-6660)*w 11*w 11*w 13 +
    (11520)*w 11*w 12*w 13 +
    (-4500)*w 12*w 12*w 13 +
    (-810)*w 13*w 13 +
    (-4050)*w 3*w 14 +
    (-1350)*w 6*w 14 +
    (3600)*w 11*w 11*w 14 +
    (-4950)*w 11*w 12*w 14 +
    (1575)*w 12*w 12*w 14 +
    (4320)*w 11*w 15 +
    (-3780)*w 12*w 15 +
    (-1782)*w 11*w 16*w 16 +
    (2106)*w 12*w 16*w 16 +
    (-1620)*w 17 +
    (-3375)*w 11*w 18 +
    (2700)*w 12*w 18 +
    (2025)*w 20

def lastP14E := num (-1350)*sym 0 +
    num (-6075)*sym 2*sym 2 +
    num (4050)*sym 3*sym 4 +
    num (-4050)*sym 2*sym 5 +
    num (-810)*sym 5*sym 5 +
    num (-4050)*sym 9 +
    num (-15750)*sym 1*sym 10 +
    num (-1350)*sym 2*sym 10*sym 10 +
    num (-450)*sym 5*sym 10*sym 10 +
    num (2900)*sym 10*sym 10*sym 10*sym 10 +
    num (18000)*sym 1*sym 11 +
    num (-2700)*sym 2*sym 10*sym 11 +
    num (-900)*sym 5*sym 10*sym 11 +
    num (-6250)*sym 10*sym 10*sym 10*sym 11 +
    num (2700)*sym 2*sym 11*sym 11 +
    num (900)*sym 5*sym 11*sym 11 +
    num (3450)*sym 10*sym 10*sym 11*sym 11 +
    num (125)*sym 10*sym 11*sym 11*sym 11 +
    num (-325)*sym 11*sym 11*sym 11*sym 11 +
    num (8100)*sym 2*sym 12 +
    num (2700)*sym 5*sym 12 +
    num (-6660)*sym 10*sym 10*sym 12 +
    num (11520)*sym 10*sym 11*sym 12 +
    num (-4500)*sym 11*sym 11*sym 12 +
    num (-810)*sym 12*sym 12 +
    num (-4050)*sym 2*sym 13 +
    num (-1350)*sym 5*sym 13 +
    num (3600)*sym 10*sym 10*sym 13 +
    num (-4950)*sym 10*sym 11*sym 13 +
    num (1575)*sym 11*sym 11*sym 13 +
    num (4320)*sym 10*sym 14 +
    num (-3780)*sym 11*sym 14 +
    num (-1782)*sym 10*sym 15*sym 15 +
    num (2106)*sym 11*sym 15*sym 15 +
    num (-1620)*sym 16 +
    num (-3375)*sym 10*sym 17 +
    num (2700)*sym 11*sym 17 +
    num (2025)*sym 19

theorem readLast14 : lastP14E.read (adjust w)=lastP14 w := by
  simp only [lastP14E,Expr.read_mul,Expr.read_add,num_read,
    sym_read w 0 (by decide),
    sym_read w 1 (by decide),
    sym_read w 2 (by decide),
    sym_read w 3 (by decide),
    sym_read w 4 (by decide),
    sym_read w 5 (by decide),
    sym_read w 9 (by decide),
    sym_read w 10 (by decide),
    sym_read w 11 (by decide),
    sym_read w 12 (by decide),
    sym_read w 13 (by decide),
    sym_read w 14 (by decide),
    sym_read w 15 (by decide),
    sym_read w 16 (by decide),
    sym_read w 17 (by decide),
    sym_read w 19 (by decide)]
  norm_num [lastP14]

theorem testLast14 :
    Expr.agrees 0 (num 4050*Expr.lit (clear (filter .inner .meeting false 14))) lastP14E=true := by
  decide +kernel

include unit in
theorem resultLast14 : (4050:K)*value w (filter .inner .meeting false 14)=lastP14 w := by
  have e := from_face w unit 4050 _ _ (testLast14)
  rw [readLast14] at e
  rw [show algebraMap ℚ K 4050=(4050:K) by rw [map_ofNat]] at e
  exact e

def lastP15 :=
    (-45)*w 3 +
    (9)*w 4 +
    (60)*w 5 +
    (-15)*w 6 +
    (-5)*w 11*w 11 +
    (-10)*w 11*w 12 +
    (10)*w 12*w 12 +
    (30)*w 13 +
    (-15)*w 14

def lastP15E := num (-45)*sym 2 +
    num (9)*sym 3 +
    num (60)*sym 4 +
    num (-15)*sym 5 +
    num (-5)*sym 10*sym 10 +
    num (-10)*sym 10*sym 11 +
    num (10)*sym 11*sym 11 +
    num (30)*sym 12 +
    num (-15)*sym 13

theorem readLast15 : lastP15E.read (adjust w)=lastP15 w := by
  simp only [lastP15E,Expr.read_mul,Expr.read_add,num_read,
    sym_read w 2 (by decide),
    sym_read w 3 (by decide),
    sym_read w 4 (by decide),
    sym_read w 5 (by decide),
    sym_read w 10 (by decide),
    sym_read w 11 (by decide),
    sym_read w 12 (by decide),
    sym_read w 13 (by decide)]
  norm_num [lastP15]

theorem testLast15 :
    Expr.agrees 0 (num 45*Expr.lit (clear (filter .inner .meeting false 15))) lastP15E=true := by
  decide +kernel

include unit in
theorem resultLast15 : (45:K)*value w (filter .inner .meeting false 15)=lastP15 w := by
  have e := from_face w unit 45 _ _ (testLast15)
  rw [readLast15] at e
  rw [show algebraMap ℚ K 45=(45:K) by rw [map_ofNat]] at e
  exact e


#print axioms resultLast0
#print axioms resultLast2
#print axioms resultLast3
#print axioms resultLast8
#print axioms resultLast9
#print axioms resultLast10
#print axioms resultLast12
#print axioms resultLast13
#print axioms resultLast14
#print axioms resultLast15
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Weighted
