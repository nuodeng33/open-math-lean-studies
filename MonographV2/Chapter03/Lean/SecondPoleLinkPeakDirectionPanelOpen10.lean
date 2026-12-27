import BReflection.TransferCerts.Batch02
import BReflection.TransferCerts.Batch05
import BReflection.TransferCerts.Batch08
import BReflection.TransferCerts.Batch09
import BReflection.TransferCerts.Batch10
import BReflection.TransferCerts.Batch11
import BReflection.TransferCerts.Batch12
import BReflection.TransferCerts.Batch14
import SecondPoleLinkPeakDirectionRowAgreement
import SecondPoleLinkPeakDirectionRequirements
import BReflection.TransferCerts.Batch06
import BReflection.TransferCerts.Batch07
import BReflection.TransferCerts.Batch01
import BReflection.TransferCerts.Batch04
import BReflection.TransferCerts.Batch13

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection
noncomputable section
set_option maxHeartbeats 66000000
set_option maxRecDepth 68000
variable {K : Type} [Field K] [CharP K 31] {x : Fin 11→K}

def k_te0410r : Key := ⟨0,some 2,true,false,3⟩
def p_te0410r : Wiring 5 where
  slot := ![2,4,3,1,1,6,5,0,0,0,1]
  back j := match j with
    | 0 => 0
    | 1 => 2
    | 2 => 1
    | 3 => 6
    | 4 => 5
    | _ => 0
  limit := 5

#print axioms k_te0410r
#print axioms p_te0410r

theorem reject_te0410r (h : Marked k_te0410r x) : False := by
  exact Wiring.stop (p:=p_te0410r) (k:=k_te0410r) (fuel:=16)
    (rows:=[1,4,5,6,7,8,9,10]) (raw:=TransferCerts.sys261_reflection_tenth_complete_te0410r_orig)
    (Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel))
    (Pending.from_unit TransferCerts.sys261_reflection_tenth_complete_te0410r_unit_ideal) h
#print axioms reject_te0410r

def k_te0411w : Key := ⟨0,some 2,true,true,0⟩
def p_te0411w : Wiring 7 where
  slot := ![2,4,3,1,1,5,1,1,6,7,8]
  back j := match j with
    | 0 => 0
    | 1 => 2
    | 2 => 1
    | 3 => 5
    | 4 => 8
    | 5 => 9
    | 6 => 10
    | _ => 0
  limit := 7

#print axioms k_te0411w
#print axioms p_te0411w

theorem reject_te0411w (h : Marked k_te0411w x) : False := by
  exact Wiring.stop (p:=p_te0411w) (k:=k_te0411w) (fuel:=20)
    (rows:=[0,1,2,3,4,5,6,7,8,9,10]) (raw:=TransferCerts.sys269_reflection_tenth_complete_te0411w_orig)
    (Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel))
    (Pending.from_unit TransferCerts.sys269_reflection_tenth_complete_te0411w_unit_ideal) h
#print axioms reject_te0411w

def k_te1000b : Key := ⟨1,none,false,false,1⟩
def p_te1000b : Wiring 8 where
  slot := ![2,3,1,4,5,7,6,0,1,8,9]
  back j := match j with
    | 0 => 0
    | 1 => 1
    | 2 => 3
    | 3 => 4
    | 4 => 6
    | 5 => 5
    | 6 => 9
    | 7 => 10
    | _ => 0
  limit := 8

#print axioms k_te1000b
#print axioms p_te1000b

theorem reject_te1000b (B : Pending.Boundary) (h : Marked k_te1000b x) : False := by
  exact Wiring.stop (p:=p_te1000b) (k:=k_te1000b) (fuel:=143)
    (rows:=[0,1,2,3,4,5,6,7,8,9,10]) (raw:=Pending.orig270)
    (Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel))
    (B.e270) h
#print axioms reject_te1000b

def k_te1000r : Key := ⟨1,none,false,false,3⟩
def p_te1000r : Wiring 6 where
  slot := ![2,3,1,4,5,7,6,0,0,0,1]
  back j := match j with
    | 0 => 0
    | 1 => 1
    | 2 => 3
    | 3 => 4
    | 4 => 6
    | 5 => 5
    | _ => 0
  limit := 6

#print axioms k_te1000r
#print axioms p_te1000r

theorem reject_te1000r (h : Marked k_te1000r x) : False := by
  exact Wiring.stop (p:=p_te1000r) (k:=k_te1000r) (fuel:=15)
    (rows:=[1,2,4,5,6,7,8,9,10]) (raw:=TransferCerts.sys271_reflection_tenth_complete_te1000r_orig)
    (Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel))
    (Pending.from_unit TransferCerts.sys271_reflection_tenth_complete_te1000r_unit_ideal) h
#print axioms reject_te1000r

def k_te1001b : Key := ⟨1,none,false,true,1⟩
def p_te1001b : Wiring 7 where
  slot := ![2,3,1,4,5,6,1,0,1,7,8]
  back j := match j with
    | 0 => 0
    | 1 => 1
    | 2 => 3
    | 3 => 4
    | 4 => 5
    | 5 => 9
    | 6 => 10
    | _ => 0
  limit := 7

#print axioms k_te1001b
#print axioms p_te1001b

theorem reject_te1001b (h : Marked k_te1001b x) : False := by
  exact Wiring.stop (p:=p_te1001b) (k:=k_te1001b) (fuel:=12)
    (rows:=[0,1,2,3,5,6,7,8,9,10]) (raw:=TransferCerts.sys280_reflection_tenth_complete_te1001b_orig)
    (Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel))
    (Pending.from_unit TransferCerts.sys280_reflection_tenth_complete_te1001b_unit_ideal) h
#print axioms reject_te1001b

def k_te1100w : Key := ⟨1,some 0,false,false,0⟩
def p_te1100w : Wiring 8 where
  slot := ![1,2,1,3,4,6,5,1,7,8,9]
  back j := match j with
    | 0 => 1
    | 1 => 3
    | 2 => 4
    | 3 => 6
    | 4 => 5
    | 5 => 8
    | 6 => 9
    | 7 => 10
    | _ => 0
  limit := 8

#print axioms k_te1100w
#print axioms p_te1100w

theorem reject_te1100w (h : Marked k_te1100w x) : False := by
  exact Wiring.stop (p:=p_te1100w) (k:=k_te1100w) (fuel:=100)
    (rows:=[0,1,2,3,4,5,6,7,8,9,10]) (raw:=TransferCerts.sys291_reflection_tenth_complete_te1100w_orig)
    (Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel))
    (Pending.from_unit TransferCerts.sys291_reflection_tenth_complete_te1100w_unit_ideal) h
#print axioms reject_te1100w

def k_te1100b : Key := ⟨1,some 0,false,false,1⟩
def p_te1100b : Wiring 7 where
  slot := ![1,2,1,3,4,6,5,0,1,7,8]
  back j := match j with
    | 0 => 1
    | 1 => 3
    | 2 => 4
    | 3 => 6
    | 4 => 5
    | 5 => 9
    | 6 => 10
    | _ => 0
  limit := 7

#print axioms k_te1100b
#print axioms p_te1100b

theorem reject_te1100b (h : Marked k_te1100b x) : False := by
  exact Wiring.stop (p:=p_te1100b) (k:=k_te1100b) (fuel:=52)
    (rows:=[0,1,2,3,4,5,6,7,8,9,10]) (raw:=TransferCerts.sys289_reflection_tenth_complete_te1100b_orig)
    (Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel))
    (Pending.from_unit TransferCerts.sys289_reflection_tenth_complete_te1100b_unit_ideal) h
#print axioms reject_te1100b

def k_te1100r : Key := ⟨1,some 0,false,false,3⟩
def p_te1100r : Wiring 5 where
  slot := ![1,2,1,3,4,6,5,0,0,0,1]
  back j := match j with
    | 0 => 1
    | 1 => 3
    | 2 => 4
    | 3 => 6
    | 4 => 5
    | _ => 0
  limit := 5

#print axioms k_te1100r
#print axioms p_te1100r

theorem reject_te1100r (h : Marked k_te1100r x) : False := by
  exact Wiring.stop (p:=p_te1100r) (k:=k_te1100r) (fuel:=11)
    (rows:=[1,2,4,5,6,7,8,9,10]) (raw:=TransferCerts.sys290_reflection_tenth_complete_te1100r_orig)
    (Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel))
    (Pending.from_unit TransferCerts.sys290_reflection_tenth_complete_te1100r_unit_ideal) h
#print axioms reject_te1100r

def k_te1101w : Key := ⟨1,some 0,false,true,0⟩
def p_te1101w : Wiring 7 where
  slot := ![1,2,1,3,4,5,1,1,6,7,8]
  back j := match j with
    | 0 => 1
    | 1 => 3
    | 2 => 4
    | 3 => 5
    | 4 => 8
    | 5 => 9
    | 6 => 10
    | _ => 0
  limit := 7

#print axioms k_te1101w
#print axioms p_te1101w

theorem reject_te1101w (h : Marked k_te1101w x) : False := by
  exact Wiring.stop (p:=p_te1101w) (k:=k_te1101w) (fuel:=12)
    (rows:=[0,1,2,3,5,6,7,8,9,10]) (raw:=TransferCerts.sys293_reflection_tenth_complete_te1101w_orig)
    (Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel))
    (Pending.from_unit TransferCerts.sys293_reflection_tenth_complete_te1101w_unit_ideal) h
#print axioms reject_te1101w

def k_te1101b : Key := ⟨1,some 0,false,true,1⟩
def p_te1101b : Wiring 6 where
  slot := ![1,2,1,3,4,5,1,0,1,6,7]
  back j := match j with
    | 0 => 1
    | 1 => 3
    | 2 => 4
    | 3 => 5
    | 4 => 9
    | 5 => 10
    | _ => 0
  limit := 6

#print axioms k_te1101b
#print axioms p_te1101b

theorem reject_te1101b (h : Marked k_te1101b x) : False := by
  exact Wiring.stop (p:=p_te1101b) (k:=k_te1101b) (fuel:=11)
    (rows:=[0,1,2,3,5,6,7,8,9,10]) (raw:=TransferCerts.sys292_reflection_tenth_complete_te1101b_orig)
    (Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel))
    (Pending.from_unit TransferCerts.sys292_reflection_tenth_complete_te1101b_unit_ideal) h
#print axioms reject_te1101b

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection
noncomputable section
set_option maxHeartbeats 66000000
set_option maxRecDepth 68000
variable {K : Type} [Field K] [CharP K 31] {x : Fin 11→K}

def k_te1300w : Key := ⟨1,some 1,false,false,0⟩
def p_te1300w : Wiring 8 where
  slot := ![2,1,1,3,4,6,5,1,7,8,9]
  back j := match j with
    | 0 => 0
    | 1 => 3
    | 2 => 4
    | 3 => 6
    | 4 => 5
    | 5 => 8
    | 6 => 9
    | 7 => 10
    | _ => 0
  limit := 8

#print axioms k_te1300w
#print axioms p_te1300w

theorem reject_te1300w (B : Pending.Boundary) (h : Marked k_te1300w x) : False := by
  exact Wiring.stop (p:=p_te1300w) (k:=k_te1300w) (fuel:=544)
    (rows:=[0,1,2,3,4,5,6,7,8,9,10]) (raw:=Pending.orig295)
    (Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel))
    (B.e295) h
#print axioms reject_te1300w

def k_te1300b : Key := ⟨1,some 1,false,false,1⟩
def p_te1300b : Wiring 7 where
  slot := ![2,1,1,3,4,6,5,0,1,7,8]
  back j := match j with
    | 0 => 0
    | 1 => 3
    | 2 => 4
    | 3 => 6
    | 4 => 5
    | 5 => 9
    | 6 => 10
    | _ => 0
  limit := 7

#print axioms k_te1300b
#print axioms p_te1300b

theorem reject_te1300b (h : Marked k_te1300b x) : False := by
  exact Wiring.stop (p:=p_te1300b) (k:=k_te1300b) (fuel:=61)
    (rows:=[0,1,2,3,4,5,6,7,8,9,10]) (raw:=TransferCerts.sys294_reflection_tenth_complete_te1300b_orig)
    (Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel))
    (Pending.from_unit TransferCerts.sys294_reflection_tenth_complete_te1300b_unit_ideal) h
#print axioms reject_te1300b

def k_te1301w : Key := ⟨1,some 1,false,true,0⟩
def p_te1301w : Wiring 7 where
  slot := ![2,1,1,3,4,5,1,1,6,7,8]
  back j := match j with
    | 0 => 0
    | 1 => 3
    | 2 => 4
    | 3 => 5
    | 4 => 8
    | 5 => 9
    | 6 => 10
    | _ => 0
  limit := 7

#print axioms k_te1301w
#print axioms p_te1301w

theorem reject_te1301w (h : Marked k_te1301w x) : False := by
  exact Wiring.stop (p:=p_te1301w) (k:=k_te1301w) (fuel:=12)
    (rows:=[0,1,2,3,5,6,7,8,9,10]) (raw:=TransferCerts.sys297_reflection_tenth_complete_te1301w_orig)
    (Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel))
    (Pending.from_unit TransferCerts.sys297_reflection_tenth_complete_te1301w_unit_ideal) h
#print axioms reject_te1301w

def k_te1301b : Key := ⟨1,some 1,false,true,1⟩
def p_te1301b : Wiring 6 where
  slot := ![2,1,1,3,4,5,1,0,1,6,7]
  back j := match j with
    | 0 => 0
    | 1 => 3
    | 2 => 4
    | 3 => 5
    | 4 => 9
    | 5 => 10
    | _ => 0
  limit := 6

#print axioms k_te1301b
#print axioms p_te1301b

theorem reject_te1301b (h : Marked k_te1301b x) : False := by
  exact Wiring.stop (p:=p_te1301b) (k:=k_te1301b) (fuel:=11)
    (rows:=[0,1,2,3,5,6,7,8,9,10]) (raw:=TransferCerts.sys296_reflection_tenth_complete_te1301b_orig)
    (Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel))
    (Pending.from_unit TransferCerts.sys296_reflection_tenth_complete_te1301b_unit_ideal) h
#print axioms reject_te1301b

def k_te1400w : Key := ⟨1,some 2,false,false,0⟩
def p_te1400w : Wiring 8 where
  slot := ![2,3,1,1,4,6,5,1,7,8,9]
  back j := match j with
    | 0 => 0
    | 1 => 1
    | 2 => 4
    | 3 => 6
    | 4 => 5
    | 5 => 8
    | 6 => 9
    | 7 => 10
    | _ => 0
  limit := 8

#print axioms k_te1400w
#print axioms p_te1400w

theorem reject_te1400w (B : Pending.Boundary) (h : Marked k_te1400w x) : False := by
  exact Wiring.stop (p:=p_te1400w) (k:=k_te1400w) (fuel:=494)
    (rows:=[0,1,2,3,4,5,6,7,8,9,10]) (raw:=Pending.orig300)
    (Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel))
    (B.e300) h
#print axioms reject_te1400w

def k_te1400b : Key := ⟨1,some 2,false,false,1⟩
def p_te1400b : Wiring 7 where
  slot := ![2,3,1,1,4,6,5,0,1,7,8]
  back j := match j with
    | 0 => 0
    | 1 => 1
    | 2 => 4
    | 3 => 6
    | 4 => 5
    | 5 => 9
    | 6 => 10
    | _ => 0
  limit := 7

#print axioms k_te1400b
#print axioms p_te1400b

theorem reject_te1400b (h : Marked k_te1400b x) : False := by
  exact Wiring.stop (p:=p_te1400b) (k:=k_te1400b) (fuel:=55)
    (rows:=[0,1,2,3,4,5,6,7,8,9,10]) (raw:=TransferCerts.sys298_reflection_tenth_complete_te1400b_orig)
    (Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel))
    (Pending.from_unit TransferCerts.sys298_reflection_tenth_complete_te1400b_unit_ideal) h
#print axioms reject_te1400b

def k_te1400r : Key := ⟨1,some 2,false,false,3⟩
def p_te1400r : Wiring 5 where
  slot := ![2,3,1,1,4,6,5,0,0,0,1]
  back j := match j with
    | 0 => 0
    | 1 => 1
    | 2 => 4
    | 3 => 6
    | 4 => 5
    | _ => 0
  limit := 5

#print axioms k_te1400r
#print axioms p_te1400r

theorem reject_te1400r (h : Marked k_te1400r x) : False := by
  exact Wiring.stop (p:=p_te1400r) (k:=k_te1400r) (fuel:=11)
    (rows:=[1,2,4,5,6,7,8,9,10]) (raw:=TransferCerts.sys299_reflection_tenth_complete_te1400r_orig)
    (Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel))
    (Pending.from_unit TransferCerts.sys299_reflection_tenth_complete_te1400r_unit_ideal) h
#print axioms reject_te1400r

def k_te1401w : Key := ⟨1,some 2,false,true,0⟩
def p_te1401w : Wiring 7 where
  slot := ![2,3,1,1,4,5,1,1,6,7,8]
  back j := match j with
    | 0 => 0
    | 1 => 1
    | 2 => 4
    | 3 => 5
    | 4 => 8
    | 5 => 9
    | 6 => 10
    | _ => 0
  limit := 7

#print axioms k_te1401w
#print axioms p_te1401w

theorem reject_te1401w (h : Marked k_te1401w x) : False := by
  exact Wiring.stop (p:=p_te1401w) (k:=k_te1401w) (fuel:=12)
    (rows:=[0,1,2,3,5,6,7,8,9,10]) (raw:=TransferCerts.sys302_reflection_tenth_complete_te1401w_orig)
    (Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel))
    (Pending.from_unit TransferCerts.sys302_reflection_tenth_complete_te1401w_unit_ideal) h
#print axioms reject_te1401w

def k_te1401b : Key := ⟨1,some 2,false,true,1⟩
def p_te1401b : Wiring 6 where
  slot := ![2,3,1,1,4,5,1,0,1,6,7]
  back j := match j with
    | 0 => 0
    | 1 => 1
    | 2 => 4
    | 3 => 5
    | 4 => 9
    | 5 => 10
    | _ => 0
  limit := 6

#print axioms k_te1401b
#print axioms p_te1401b

theorem reject_te1401b (h : Marked k_te1401b x) : False := by
  exact Wiring.stop (p:=p_te1401b) (k:=k_te1401b) (fuel:=11)
    (rows:=[0,1,2,3,5,6,7,8,9,10]) (raw:=TransferCerts.sys301_reflection_tenth_complete_te1401b_orig)
    (Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel))
    (Pending.from_unit TransferCerts.sys301_reflection_tenth_complete_te1401b_unit_ideal) h
#print axioms reject_te1401b

def k_te2000b : Key := ⟨2,none,false,false,1⟩
def p_te2000b : Wiring 7 where
  slot := ![2,3,0,4,5,1,6,0,1,7,8]
  back j := match j with
    | 0 => 0
    | 1 => 1
    | 2 => 3
    | 3 => 4
    | 4 => 6
    | 5 => 9
    | 6 => 10
    | _ => 0
  limit := 7

#print axioms k_te2000b
#print axioms p_te2000b

theorem reject_te2000b (h : Marked k_te2000b x) : False := by
  exact Wiring.stop (p:=p_te2000b) (k:=k_te2000b) (fuel:=18)
    (rows:=[1,2,3,4,5,6,7,8,9,10]) (raw:=TransferCerts.sys303_reflection_tenth_complete_te2000b_orig)
    (Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel))
    (Pending.from_unit TransferCerts.sys303_reflection_tenth_complete_te2000b_unit_ideal) h
#print axioms reject_te2000b

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection
noncomputable section
set_option maxHeartbeats 66000000
set_option maxRecDepth 68000
variable {K : Type} [Field K] [CharP K 31] {x : Fin 11→K}

def k_te2000g : Key := ⟨2,none,false,false,2⟩
def p_te2000g : Wiring 6 where
  slot := ![2,3,0,4,5,1,6,0,0,1,7]
  back j := match j with
    | 0 => 0
    | 1 => 1
    | 2 => 3
    | 3 => 4
    | 4 => 6
    | 5 => 10
    | _ => 0
  limit := 6

#print axioms k_te2000g
#print axioms p_te2000g

theorem reject_te2000g (h : Marked k_te2000g x) : False := by
  exact Wiring.stop (p:=p_te2000g) (k:=k_te2000g) (fuel:=12)
    (rows:=[1,2,4,5,6,7,8,9,10]) (raw:=TransferCerts.sys304_reflection_tenth_complete_te2000g_orig)
    (Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel))
    (Pending.from_unit TransferCerts.sys304_reflection_tenth_complete_te2000g_unit_ideal) h
#print axioms reject_te2000g

def k_te2010b : Key := ⟨2,none,true,false,1⟩
def p_te2010b : Wiring 6 where
  slot := ![2,3,0,4,1,1,5,0,1,6,7]
  back j := match j with
    | 0 => 0
    | 1 => 1
    | 2 => 3
    | 3 => 6
    | 4 => 9
    | 5 => 10
    | _ => 0
  limit := 6

#print axioms k_te2010b
#print axioms p_te2010b

theorem reject_te2010b (h : Marked k_te2010b x) : False := by
  exact Wiring.stop (p:=p_te2010b) (k:=k_te2010b) (fuel:=18)
    (rows:=[2,4,5,6,7,8,9,10]) (raw:=TransferCerts.sys312_reflection_tenth_complete_te2010b_orig)
    (Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel))
    (Pending.from_unit TransferCerts.sys312_reflection_tenth_complete_te2010b_unit_ideal) h
#print axioms reject_te2010b

def k_te2100w : Key := ⟨2,some 0,false,false,0⟩
def p_te2100w : Wiring 7 where
  slot := ![1,2,0,3,4,1,5,1,6,7,8]
  back j := match j with
    | 0 => 1
    | 1 => 3
    | 2 => 4
    | 3 => 6
    | 4 => 8
    | 5 => 9
    | 6 => 10
    | _ => 0
  limit := 7

#print axioms k_te2100w
#print axioms p_te2100w

theorem reject_te2100w (h : Marked k_te2100w x) : False := by
  exact Wiring.stop (p:=p_te2100w) (k:=k_te2100w) (fuel:=17)
    (rows:=[1,2,3,4,5,6,7,8,9,10]) (raw:=TransferCerts.sys321_reflection_tenth_complete_te2100w_orig)
    (Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel))
    (Pending.from_unit TransferCerts.sys321_reflection_tenth_complete_te2100w_unit_ideal) h
#print axioms reject_te2100w

def k_te2100b : Key := ⟨2,some 0,false,false,1⟩
def p_te2100b : Wiring 6 where
  slot := ![1,2,0,3,4,1,5,0,1,6,7]
  back j := match j with
    | 0 => 1
    | 1 => 3
    | 2 => 4
    | 3 => 6
    | 4 => 9
    | 5 => 10
    | _ => 0
  limit := 6

#print axioms k_te2100b
#print axioms p_te2100b

theorem reject_te2100b (h : Marked k_te2100b x) : False := by
  exact Wiring.stop (p:=p_te2100b) (k:=k_te2100b) (fuel:=16)
    (rows:=[1,2,3,4,5,6,7,8,9,10]) (raw:=TransferCerts.sys319_reflection_tenth_complete_te2100b_orig)
    (Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel))
    (Pending.from_unit TransferCerts.sys319_reflection_tenth_complete_te2100b_unit_ideal) h
#print axioms reject_te2100b

def k_te2100g : Key := ⟨2,some 0,false,false,2⟩
def p_te2100g : Wiring 5 where
  slot := ![1,2,0,3,4,1,5,0,0,1,6]
  back j := match j with
    | 0 => 1
    | 1 => 3
    | 2 => 4
    | 3 => 6
    | 4 => 10
    | _ => 0
  limit := 5

#print axioms k_te2100g
#print axioms p_te2100g

theorem reject_te2100g (h : Marked k_te2100g x) : False := by
  exact Wiring.stop (p:=p_te2100g) (k:=k_te2100g) (fuel:=11)
    (rows:=[1,2,4,5,6,7,8,9,10]) (raw:=TransferCerts.sys320_reflection_tenth_complete_te2100g_orig)
    (Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel))
    (Pending.from_unit TransferCerts.sys320_reflection_tenth_complete_te2100g_unit_ideal) h
#print axioms reject_te2100g

def k_te2110w : Key := ⟨2,some 0,true,false,0⟩
def p_te2110w : Wiring 6 where
  slot := ![1,2,0,3,1,1,4,1,5,6,7]
  back j := match j with
    | 0 => 1
    | 1 => 3
    | 2 => 6
    | 3 => 8
    | 4 => 9
    | 5 => 10
    | _ => 0
  limit := 6

#print axioms k_te2110w
#print axioms p_te2110w

theorem reject_te2110w (h : Marked k_te2110w x) : False := by
  exact Wiring.stop (p:=p_te2110w) (k:=k_te2110w) (fuel:=17)
    (rows:=[2,4,5,6,7,8,9,10]) (raw:=TransferCerts.sys323_reflection_tenth_complete_te2110w_orig)
    (Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel))
    (Pending.from_unit TransferCerts.sys323_reflection_tenth_complete_te2110w_unit_ideal) h
#print axioms reject_te2110w

def k_te2110b : Key := ⟨2,some 0,true,false,1⟩
def p_te2110b : Wiring 5 where
  slot := ![1,2,0,3,1,1,4,0,1,5,6]
  back j := match j with
    | 0 => 1
    | 1 => 3
    | 2 => 6
    | 3 => 9
    | 4 => 10
    | _ => 0
  limit := 5

#print axioms k_te2110b
#print axioms p_te2110b

theorem reject_te2110b (h : Marked k_te2110b x) : False := by
  exact Wiring.stop (p:=p_te2110b) (k:=k_te2110b) (fuel:=16)
    (rows:=[2,4,5,6,7,8,9,10]) (raw:=TransferCerts.sys322_reflection_tenth_complete_te2110b_orig)
    (Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel))
    (Pending.from_unit TransferCerts.sys322_reflection_tenth_complete_te2110b_unit_ideal) h
#print axioms reject_te2110b

def k_te2310w : Key := ⟨2,some 1,true,false,0⟩
def p_te2310w : Wiring 6 where
  slot := ![2,1,0,3,1,1,4,1,5,6,7]
  back j := match j with
    | 0 => 0
    | 1 => 3
    | 2 => 6
    | 3 => 8
    | 4 => 9
    | 5 => 10
    | _ => 0
  limit := 6

#print axioms k_te2310w
#print axioms p_te2310w

theorem reject_te2310w (h : Marked k_te2310w x) : False := by
  exact Wiring.stop (p:=p_te2310w) (k:=k_te2310w) (fuel:=17)
    (rows:=[2,4,5,6,7,8,9,10]) (raw:=TransferCerts.sys329_reflection_tenth_complete_te2310w_orig)
    (Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel))
    (Pending.from_unit TransferCerts.sys329_reflection_tenth_complete_te2310w_unit_ideal) h
#print axioms reject_te2310w

def k_te2400w : Key := ⟨2,some 2,false,false,0⟩
def p_te2400w : Wiring 7 where
  slot := ![2,3,0,1,4,1,5,1,6,7,8]
  back j := match j with
    | 0 => 0
    | 1 => 1
    | 2 => 4
    | 3 => 6
    | 4 => 8
    | 5 => 9
    | 6 => 10
    | _ => 0
  limit := 7

#print axioms k_te2400w
#print axioms p_te2400w

theorem reject_te2400w (h : Marked k_te2400w x) : False := by
  exact Wiring.stop (p:=p_te2400w) (k:=k_te2400w) (fuel:=17)
    (rows:=[1,2,3,4,5,6,7,8,9,10]) (raw:=TransferCerts.sys332_reflection_tenth_complete_te2400w_orig)
    (Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel))
    (Pending.from_unit TransferCerts.sys332_reflection_tenth_complete_te2400w_unit_ideal) h
#print axioms reject_te2400w

def k_te2400b : Key := ⟨2,some 2,false,false,1⟩
def p_te2400b : Wiring 6 where
  slot := ![2,3,0,1,4,1,5,0,1,6,7]
  back j := match j with
    | 0 => 0
    | 1 => 1
    | 2 => 4
    | 3 => 6
    | 4 => 9
    | 5 => 10
    | _ => 0
  limit := 6

#print axioms k_te2400b
#print axioms p_te2400b

theorem reject_te2400b (h : Marked k_te2400b x) : False := by
  exact Wiring.stop (p:=p_te2400b) (k:=k_te2400b) (fuel:=16)
    (rows:=[1,2,3,4,5,6,7,8,9,10]) (raw:=TransferCerts.sys330_reflection_tenth_complete_te2400b_orig)
    (Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel))
    (Pending.from_unit TransferCerts.sys330_reflection_tenth_complete_te2400b_unit_ideal) h
#print axioms reject_te2400b

def k_te2400g : Key := ⟨2,some 2,false,false,2⟩
def p_te2400g : Wiring 5 where
  slot := ![2,3,0,1,4,1,5,0,0,1,6]
  back j := match j with
    | 0 => 0
    | 1 => 1
    | 2 => 4
    | 3 => 6
    | 4 => 10
    | _ => 0
  limit := 5

#print axioms k_te2400g
#print axioms p_te2400g

theorem reject_te2400g (h : Marked k_te2400g x) : False := by
  exact Wiring.stop (p:=p_te2400g) (k:=k_te2400g) (fuel:=11)
    (rows:=[1,2,4,5,6,7,8,9,10]) (raw:=TransferCerts.sys331_reflection_tenth_complete_te2400g_orig)
    (Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel))
    (Pending.from_unit TransferCerts.sys331_reflection_tenth_complete_te2400g_unit_ideal) h
#print axioms reject_te2400g

def k_te2410w : Key := ⟨2,some 2,true,false,0⟩
def p_te2410w : Wiring 6 where
  slot := ![2,3,0,1,1,1,4,1,5,6,7]
  back j := match j with
    | 0 => 0
    | 1 => 1
    | 2 => 6
    | 3 => 8
    | 4 => 9
    | 5 => 10
    | _ => 0
  limit := 6

#print axioms k_te2410w
#print axioms p_te2410w

theorem reject_te2410w (h : Marked k_te2410w x) : False := by
  exact Wiring.stop (p:=p_te2410w) (k:=k_te2410w) (fuel:=17)
    (rows:=[2,4,5,6,7,8,9,10]) (raw:=TransferCerts.sys334_reflection_tenth_complete_te2410w_orig)
    (Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel))
    (Pending.from_unit TransferCerts.sys334_reflection_tenth_complete_te2410w_unit_ideal) h
#print axioms reject_te2410w

def k_te2410b : Key := ⟨2,some 2,true,false,1⟩
def p_te2410b : Wiring 5 where
  slot := ![2,3,0,1,1,1,4,0,1,5,6]
  back j := match j with
    | 0 => 0
    | 1 => 1
    | 2 => 6
    | 3 => 9
    | 4 => 10
    | _ => 0
  limit := 5

#print axioms k_te2410b
#print axioms p_te2410b

theorem reject_te2410b (h : Marked k_te2410b x) : False := by
  exact Wiring.stop (p:=p_te2410b) (k:=k_te2410b) (fuel:=16)
    (rows:=[2,4,5,6,7,8,9,10]) (raw:=TransferCerts.sys333_reflection_tenth_complete_te2410b_orig)
    (Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel))
    (Pending.from_unit TransferCerts.sys333_reflection_tenth_complete_te2410b_unit_ideal) h
#print axioms reject_te2410b

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
