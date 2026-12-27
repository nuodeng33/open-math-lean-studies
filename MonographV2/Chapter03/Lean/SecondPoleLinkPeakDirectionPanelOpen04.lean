import BReflection.TransferCerts.Batch06
import SecondPoleLinkPeakDirectionRowAgreement
import SecondPoleLinkPeakDirectionRequirements
import BReflection.TransferCerts.Batch03
import BReflection.TransferCerts.Batch07
import BReflection.TransferCerts.Batch14
import BReflection.TransferCerts.Batch01
import BReflection.TransferCerts.Batch05

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection
noncomputable section
set_option maxHeartbeats 66000000
set_option maxRecDepth 68000
variable {K : Type} [Field K] [CharP K 31] {x : Fin 11→K}

def k_te0001g : Key := ⟨0,none,false,true,2⟩
def p_te0001g : Wiring 7 where
  slot := ![2,4,3,5,6,7,1,0,0,1,8]
  back j := match j with
    | 0 => 0
    | 1 => 2
    | 2 => 1
    | 3 => 3
    | 4 => 4
    | 5 => 5
    | 6 => 10
    | _ => 0
  limit := 7

#print axioms k_te0001g
#print axioms p_te0001g

theorem reject_te0001g (h : Marked k_te0001g x) : False := by
  exact Wiring.stop (p:=p_te0001g) (k:=k_te0001g) (fuel:=21)
    (rows:=[0,1,2,3,5,6,7,8,9,10]) (raw:=TransferCerts.sys217_reflection_tenth_complete_te0001g_orig)
    (Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel))
    (Pending.from_unit TransferCerts.sys217_reflection_tenth_complete_te0001g_unit_ideal) h
#print axioms reject_te0001g

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection
noncomputable section
set_option maxHeartbeats 66000000
set_option maxRecDepth 68000
variable {K : Type} [Field K] [CharP K 31] {x : Fin 11→K}

def k_te0010w : Key := ⟨0,none,true,false,0⟩
def p_te0010w : Wiring 9 where
  slot := ![2,4,3,5,1,7,6,1,8,9,10]
  back j := match j with
    | 0 => 0
    | 1 => 2
    | 2 => 1
    | 3 => 3
    | 4 => 6
    | 5 => 5
    | 6 => 8
    | 7 => 9
    | 8 => 10
    | _ => 0
  limit := 9

#print axioms k_te0010w
#print axioms p_te0010w

theorem reject_te0010w (B : Pending.Boundary) (h : Marked k_te0010w x) : False := by
  exact Wiring.stop (p:=p_te0010w) (k:=k_te0010w) (fuel:=2502)
    (rows:=[0,1,2,3,4,5,6,7,8,9,10]) (raw:=Pending.orig220)
    (Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel))
    (B.e220) h
#print axioms reject_te0010w

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection
noncomputable section
set_option maxHeartbeats 66000000
set_option maxRecDepth 68000
variable {K : Type} [Field K] [CharP K 31] {x : Fin 11→K}

def k_te0010b : Key := ⟨0,none,true,false,1⟩
def p_te0010b : Wiring 8 where
  slot := ![2,4,3,5,1,7,6,0,1,8,9]
  back j := match j with
    | 0 => 0
    | 1 => 2
    | 2 => 1
    | 3 => 3
    | 4 => 6
    | 5 => 5
    | 6 => 9
    | 7 => 10
    | _ => 0
  limit := 8

#print axioms k_te0010b
#print axioms p_te0010b

theorem reject_te0010b (B : Pending.Boundary) (h : Marked k_te0010b x) : False := by
  exact Wiring.stop (p:=p_te0010b) (k:=k_te0010b) (fuel:=239)
    (rows:=[0,1,2,3,4,5,6,7,8,9,10]) (raw:=Pending.orig218)
    (Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel))
    (B.e218) h
#print axioms reject_te0010b

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection
noncomputable section
set_option maxHeartbeats 66000000
set_option maxRecDepth 68000
variable {K : Type} [Field K] [CharP K 31] {x : Fin 11→K}

def k_te0010r : Key := ⟨0,none,true,false,3⟩
def p_te0010r : Wiring 6 where
  slot := ![2,4,3,5,1,7,6,0,0,0,1]
  back j := match j with
    | 0 => 0
    | 1 => 2
    | 2 => 1
    | 3 => 3
    | 4 => 6
    | 5 => 5
    | _ => 0
  limit := 6

#print axioms k_te0010r
#print axioms p_te0010r

theorem reject_te0010r (h : Marked k_te0010r x) : False := by
  exact Wiring.stop (p:=p_te0010r) (k:=k_te0010r) (fuel:=70)
    (rows:=[1,4,5,6,7,8,9,10]) (raw:=TransferCerts.sys219_reflection_tenth_complete_te0010r_orig)
    (Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel))
    (Pending.from_unit TransferCerts.sys219_reflection_tenth_complete_te0010r_unit_ideal) h
#print axioms reject_te0010r

def k_te0011w : Key := ⟨0,none,true,true,0⟩
def p_te0011w : Wiring 8 where
  slot := ![2,4,3,5,1,6,1,1,7,8,9]
  back j := match j with
    | 0 => 0
    | 1 => 2
    | 2 => 1
    | 3 => 3
    | 4 => 5
    | 5 => 8
    | 6 => 9
    | 7 => 10
    | _ => 0
  limit := 8

#print axioms k_te0011w
#print axioms p_te0011w

theorem reject_te0011w (h : Marked k_te0011w x) : False := by
  exact Wiring.stop (p:=p_te0011w) (k:=k_te0011w) (fuel:=37)
    (rows:=[0,1,2,3,4,5,6,7,8,9,10]) (raw:=TransferCerts.sys222_reflection_tenth_complete_te0011w_orig)
    (Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel))
    (Pending.from_unit TransferCerts.sys222_reflection_tenth_complete_te0011w_unit_ideal) h
#print axioms reject_te0011w

def k_te0011b : Key := ⟨0,none,true,true,1⟩
def p_te0011b : Wiring 7 where
  slot := ![2,4,3,5,1,6,1,0,1,7,8]
  back j := match j with
    | 0 => 0
    | 1 => 2
    | 2 => 1
    | 3 => 3
    | 4 => 5
    | 5 => 9
    | 6 => 10
    | _ => 0
  limit := 7

#print axioms k_te0011b
#print axioms p_te0011b

theorem reject_te0011b (h : Marked k_te0011b x) : False := by
  exact Wiring.stop (p:=p_te0011b) (k:=k_te0011b) (fuel:=29)
    (rows:=[0,1,2,3,4,5,6,7,8,9,10]) (raw:=TransferCerts.sys221_reflection_tenth_complete_te0011b_orig)
    (Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel))
    (Pending.from_unit TransferCerts.sys221_reflection_tenth_complete_te0011b_unit_ideal) h
#print axioms reject_te0011b

def k_te0100w : Key := ⟨0,some 0,false,false,0⟩
def p_te0100w : Wiring 9 where
  slot := ![1,3,2,4,5,7,6,1,8,9,10]
  back j := match j with
    | 0 => 2
    | 1 => 1
    | 2 => 3
    | 3 => 4
    | 4 => 6
    | 5 => 5
    | 6 => 8
    | 7 => 9
    | 8 => 10
    | _ => 0
  limit := 9

#print axioms k_te0100w
#print axioms p_te0100w

theorem reject_te0100w (B : Pending.Boundary) (h : Marked k_te0100w x) : False := by
  exact Wiring.stop (p:=p_te0100w) (k:=k_te0100w) (fuel:=2502)
    (rows:=[0,1,2,3,4,5,6,7,8,9,10]) (raw:=Pending.orig226)
    (Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel))
    (B.e226) h
#print axioms reject_te0100w

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection
noncomputable section
set_option maxHeartbeats 66000000
set_option maxRecDepth 68000
variable {K : Type} [Field K] [CharP K 31] {x : Fin 11→K}

def k_te0100b : Key := ⟨0,some 0,false,false,1⟩
def p_te0100b : Wiring 8 where
  slot := ![1,3,2,4,5,7,6,0,1,8,9]
  back j := match j with
    | 0 => 2
    | 1 => 1
    | 2 => 3
    | 3 => 4
    | 4 => 6
    | 5 => 5
    | 6 => 9
    | 7 => 10
    | _ => 0
  limit := 8

#print axioms k_te0100b
#print axioms p_te0100b

theorem reject_te0100b (B : Pending.Boundary) (h : Marked k_te0100b x) : False := by
  exact Wiring.stop (p:=p_te0100b) (k:=k_te0100b) (fuel:=1919)
    (rows:=[0,1,2,3,4,5,6,7,8,9,10]) (raw:=Pending.orig223)
    (Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel))
    (B.e223) h
#print axioms reject_te0100b

def k_te0100g : Key := ⟨0,some 0,false,false,2⟩
def p_te0100g : Wiring 7 where
  slot := ![1,3,2,4,5,7,6,0,0,1,8]
  back j := match j with
    | 0 => 2
    | 1 => 1
    | 2 => 3
    | 3 => 4
    | 4 => 6
    | 5 => 5
    | 6 => 10
    | _ => 0
  limit := 7

#print axioms k_te0100g
#print axioms p_te0100g

theorem reject_te0100g (h : Marked k_te0100g x) : False := by
  exact Wiring.stop (p:=p_te0100g) (k:=k_te0100g) (fuel:=49)
    (rows:=[0,1,2,3,4,5,6,7,8,9,10]) (raw:=TransferCerts.sys224_reflection_tenth_complete_te0100g_orig)
    (Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel))
    (Pending.from_unit TransferCerts.sys224_reflection_tenth_complete_te0100g_unit_ideal) h
#print axioms reject_te0100g

def k_te0100r : Key := ⟨0,some 0,false,false,3⟩
def p_te0100r : Wiring 6 where
  slot := ![1,3,2,4,5,7,6,0,0,0,1]
  back j := match j with
    | 0 => 2
    | 1 => 1
    | 2 => 3
    | 3 => 4
    | 4 => 6
    | 5 => 5
    | _ => 0
  limit := 6

#print axioms k_te0100r
#print axioms p_te0100r

theorem reject_te0100r (h : Marked k_te0100r x) : False := by
  exact Wiring.stop (p:=p_te0100r) (k:=k_te0100r) (fuel:=16)
    (rows:=[1,2,3,4,5,6,7,8,9,10]) (raw:=TransferCerts.sys225_reflection_tenth_complete_te0100r_orig)
    (Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel))
    (Pending.from_unit TransferCerts.sys225_reflection_tenth_complete_te0100r_unit_ideal) h
#print axioms reject_te0100r

def k_te0101b : Key := ⟨0,some 0,false,true,1⟩
def p_te0101b : Wiring 7 where
  slot := ![1,3,2,4,5,6,1,0,1,7,8]
  back j := match j with
    | 0 => 2
    | 1 => 1
    | 2 => 3
    | 3 => 4
    | 4 => 5
    | 5 => 9
    | 6 => 10
    | _ => 0
  limit := 7

#print axioms k_te0101b
#print axioms p_te0101b

theorem reject_te0101b (h : Marked k_te0101b x) : False := by
  exact Wiring.stop (p:=p_te0101b) (k:=k_te0101b) (fuel:=20)
    (rows:=[0,1,2,3,4,5,6,7,8,9,10]) (raw:=TransferCerts.sys227_reflection_tenth_complete_te0101b_orig)
    (Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel))
    (Pending.from_unit TransferCerts.sys227_reflection_tenth_complete_te0101b_unit_ideal) h
#print axioms reject_te0101b

def k_te0101g : Key := ⟨0,some 0,false,true,2⟩
def p_te0101g : Wiring 6 where
  slot := ![1,3,2,4,5,6,1,0,0,1,7]
  back j := match j with
    | 0 => 2
    | 1 => 1
    | 2 => 3
    | 3 => 4
    | 4 => 5
    | 5 => 10
    | _ => 0
  limit := 6

#print axioms k_te0101g
#print axioms p_te0101g

theorem reject_te0101g (h : Marked k_te0101g x) : False := by
  exact Wiring.stop (p:=p_te0101g) (k:=k_te0101g) (fuel:=11)
    (rows:=[0,1,2,3,5,6,7,8,9,10]) (raw:=TransferCerts.sys228_reflection_tenth_complete_te0101g_orig)
    (Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel))
    (Pending.from_unit TransferCerts.sys228_reflection_tenth_complete_te0101g_unit_ideal) h
#print axioms reject_te0101g

def k_te0110w : Key := ⟨0,some 0,true,false,0⟩
def p_te0110w : Wiring 8 where
  slot := ![1,3,2,4,1,6,5,1,7,8,9]
  back j := match j with
    | 0 => 2
    | 1 => 1
    | 2 => 3
    | 3 => 6
    | 4 => 5
    | 5 => 8
    | 6 => 9
    | 7 => 10
    | _ => 0
  limit := 8

#print axioms k_te0110w
#print axioms p_te0110w

theorem reject_te0110w (B : Pending.Boundary) (h : Marked k_te0110w x) : False := by
  exact Wiring.stop (p:=p_te0110w) (k:=k_te0110w) (fuel:=72)
    (rows:=[0,1,2,3,4,5,6,7,8,9,10]) (raw:=Pending.orig231)
    (Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel))
    (B.e231) h
#print axioms reject_te0110w

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
