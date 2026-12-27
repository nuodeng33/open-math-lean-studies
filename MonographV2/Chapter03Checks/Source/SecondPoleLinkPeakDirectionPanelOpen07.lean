import BReflection.TransferCerts.Batch05
import BReflection.TransferCerts.Batch07
import BReflection.TransferCerts.Batch08
import BReflection.TransferCerts.Batch09
import SecondPoleLinkPeakDirectionRowAgreement
import SecondPoleLinkPeakDirectionRequirements
import BReflection.TransferCerts.Batch01
import BReflection.TransferCerts.Batch02
import BReflection.TransferCerts.Batch06
import BReflection.TransferCerts.Batch11

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection
noncomputable section
set_option maxHeartbeats 66000000
set_option maxRecDepth 68000
variable {K : Type} [Field K] [CharP K 31] {x : Fin 11→K}

def k_te0110b : Key := ⟨0,some 0,true,false,1⟩
def p_te0110b : Wiring 7 where
  slot := ![1,3,2,4,1,6,5,0,1,7,8]
  back j := match j with
    | 0 => 2
    | 1 => 1
    | 2 => 3
    | 3 => 6
    | 4 => 5
    | 5 => 9
    | 6 => 10
    | _ => 0
  limit := 7

#print axioms k_te0110b
#print axioms p_te0110b

theorem reject_te0110b (h : Marked k_te0110b x) : False := by
  exact Wiring.stop (p:=p_te0110b) (k:=k_te0110b) (fuel:=41)
    (rows:=[0,1,2,3,4,5,6,7,8,9,10]) (raw:=TransferCerts.sys229_reflection_tenth_complete_te0110b_orig)
    (Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel))
    (Pending.from_unit TransferCerts.sys229_reflection_tenth_complete_te0110b_unit_ideal) h
#print axioms reject_te0110b

def k_te0110r : Key := ⟨0,some 0,true,false,3⟩
def p_te0110r : Wiring 5 where
  slot := ![1,3,2,4,1,6,5,0,0,0,1]
  back j := match j with
    | 0 => 2
    | 1 => 1
    | 2 => 3
    | 3 => 6
    | 4 => 5
    | _ => 0
  limit := 5

#print axioms k_te0110r
#print axioms p_te0110r

theorem reject_te0110r (h : Marked k_te0110r x) : False := by
  exact Wiring.stop (p:=p_te0110r) (k:=k_te0110r) (fuel:=16)
    (rows:=[1,4,5,6,7,8,9,10]) (raw:=TransferCerts.sys230_reflection_tenth_complete_te0110r_orig)
    (Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel))
    (Pending.from_unit TransferCerts.sys230_reflection_tenth_complete_te0110r_unit_ideal) h
#print axioms reject_te0110r

def k_te0111w : Key := ⟨0,some 0,true,true,0⟩
def p_te0111w : Wiring 7 where
  slot := ![1,3,2,4,1,5,1,1,6,7,8]
  back j := match j with
    | 0 => 2
    | 1 => 1
    | 2 => 3
    | 3 => 5
    | 4 => 8
    | 5 => 9
    | 6 => 10
    | _ => 0
  limit := 7

#print axioms k_te0111w
#print axioms p_te0111w

theorem reject_te0111w (h : Marked k_te0111w x) : False := by
  exact Wiring.stop (p:=p_te0111w) (k:=k_te0111w) (fuel:=20)
    (rows:=[0,1,2,3,4,5,6,7,8,9,10]) (raw:=TransferCerts.sys233_reflection_tenth_complete_te0111w_orig)
    (Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel))
    (Pending.from_unit TransferCerts.sys233_reflection_tenth_complete_te0111w_unit_ideal) h
#print axioms reject_te0111w

def k_te0111b : Key := ⟨0,some 0,true,true,1⟩
def p_te0111b : Wiring 6 where
  slot := ![1,3,2,4,1,5,1,0,1,6,7]
  back j := match j with
    | 0 => 2
    | 1 => 1
    | 2 => 3
    | 3 => 5
    | 4 => 9
    | 5 => 10
    | _ => 0
  limit := 6

#print axioms k_te0111b
#print axioms p_te0111b

theorem reject_te0111b (h : Marked k_te0111b x) : False := by
  exact Wiring.stop (p:=p_te0111b) (k:=k_te0111b) (fuel:=15)
    (rows:=[0,1,2,3,4,5,6,7,8,9,10]) (raw:=TransferCerts.sys232_reflection_tenth_complete_te0111b_orig)
    (Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel))
    (Pending.from_unit TransferCerts.sys232_reflection_tenth_complete_te0111b_unit_ideal) h
#print axioms reject_te0111b

def k_te0300w : Key := ⟨0,some 1,false,false,0⟩
def p_te0300w : Wiring 9 where
  slot := ![2,1,3,4,5,7,6,1,8,9,10]
  back j := match j with
    | 0 => 0
    | 1 => 2
    | 2 => 3
    | 3 => 4
    | 4 => 6
    | 5 => 5
    | 6 => 8
    | 7 => 9
    | 8 => 10
    | _ => 0
  limit := 9

#print axioms k_te0300w
#print axioms p_te0300w

theorem reject_te0300w (B : Pending.Boundary) (h : Marked k_te0300w x) : False := by
  exact Wiring.stop (p:=p_te0300w) (k:=k_te0300w) (fuel:=2502)
    (rows:=[0,1,2,3,4,5,6,7,8,9,10]) (raw:=Pending.orig238)
    (Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel))
    (B.e238) h
#print axioms reject_te0300w

def k_te0300g : Key := ⟨0,some 1,false,false,2⟩
def p_te0300g : Wiring 7 where
  slot := ![2,1,3,4,5,7,6,0,0,1,8]
  back j := match j with
    | 0 => 0
    | 1 => 2
    | 2 => 3
    | 3 => 4
    | 4 => 6
    | 5 => 5
    | 6 => 10
    | _ => 0
  limit := 7

#print axioms k_te0300g
#print axioms p_te0300g

theorem reject_te0300g (h : Marked k_te0300g x) : False := by
  exact Wiring.stop (p:=p_te0300g) (k:=k_te0300g) (fuel:=61)
    (rows:=[0,1,2,3,4,5,6,7,8,9,10]) (raw:=TransferCerts.sys237_reflection_tenth_complete_te0300g_orig)
    (Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel))
    (Pending.from_unit TransferCerts.sys237_reflection_tenth_complete_te0300g_unit_ideal) h
#print axioms reject_te0300g

def k_te0301w : Key := ⟨0,some 1,false,true,0⟩
def p_te0301w : Wiring 8 where
  slot := ![2,1,3,4,5,6,1,1,7,8,9]
  back j := match j with
    | 0 => 0
    | 1 => 2
    | 2 => 3
    | 3 => 4
    | 4 => 5
    | 5 => 8
    | 6 => 9
    | 7 => 10
    | _ => 0
  limit := 8

#print axioms k_te0301w
#print axioms p_te0301w

theorem reject_te0301w (h : Marked k_te0301w x) : False := by
  exact Wiring.stop (p:=p_te0301w) (k:=k_te0301w) (fuel:=27)
    (rows:=[0,1,2,3,4,5,6,7,8,9,10]) (raw:=TransferCerts.sys240_reflection_tenth_complete_te0301w_orig)
    (Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel))
    (Pending.from_unit TransferCerts.sys240_reflection_tenth_complete_te0301w_unit_ideal) h
#print axioms reject_te0301w

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection
noncomputable section
set_option maxHeartbeats 66000000
set_option maxRecDepth 68000
variable {K : Type} [Field K] [CharP K 31] {x : Fin 11→K}

def k_te0301g : Key := ⟨0,some 1,false,true,2⟩
def p_te0301g : Wiring 6 where
  slot := ![2,1,3,4,5,6,1,0,0,1,7]
  back j := match j with
    | 0 => 0
    | 1 => 2
    | 2 => 3
    | 3 => 4
    | 4 => 5
    | 5 => 10
    | _ => 0
  limit := 6

#print axioms k_te0301g
#print axioms p_te0301g

theorem reject_te0301g (h : Marked k_te0301g x) : False := by
  exact Wiring.stop (p:=p_te0301g) (k:=k_te0301g) (fuel:=11)
    (rows:=[0,1,2,3,5,6,7,8,9,10]) (raw:=TransferCerts.sys239_reflection_tenth_complete_te0301g_orig)
    (Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel))
    (Pending.from_unit TransferCerts.sys239_reflection_tenth_complete_te0301g_unit_ideal) h
#print axioms reject_te0301g

def k_te0310w : Key := ⟨0,some 1,true,false,0⟩
def p_te0310w : Wiring 8 where
  slot := ![2,1,3,4,1,6,5,1,7,8,9]
  back j := match j with
    | 0 => 0
    | 1 => 2
    | 2 => 3
    | 3 => 6
    | 4 => 5
    | 5 => 8
    | 6 => 9
    | 7 => 10
    | _ => 0
  limit := 8

#print axioms k_te0310w
#print axioms p_te0310w

theorem reject_te0310w (B : Pending.Boundary) (h : Marked k_te0310w x) : False := by
  exact Wiring.stop (p:=p_te0310w) (k:=k_te0310w) (fuel:=106)
    (rows:=[0,1,2,3,4,5,6,7,8,9,10]) (raw:=Pending.orig247)
    (Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel))
    (B.e247) h
#print axioms reject_te0310w

def k_te0310b : Key := ⟨0,some 1,true,false,1⟩
def p_te0310b : Wiring 7 where
  slot := ![2,1,3,4,1,6,5,0,1,7,8]
  back j := match j with
    | 0 => 0
    | 1 => 2
    | 2 => 3
    | 3 => 6
    | 4 => 5
    | 5 => 9
    | 6 => 10
    | _ => 0
  limit := 7

#print axioms k_te0310b
#print axioms p_te0310b

theorem reject_te0310b (h : Marked k_te0310b x) : False := by
  exact Wiring.stop (p:=p_te0310b) (k:=k_te0310b) (fuel:=41)
    (rows:=[0,1,2,3,4,5,6,7,8,9,10]) (raw:=TransferCerts.sys241_reflection_tenth_complete_te0310b_orig)
    (Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel))
    (Pending.from_unit TransferCerts.sys241_reflection_tenth_complete_te0310b_unit_ideal) h
#print axioms reject_te0310b

def k_te0311w : Key := ⟨0,some 1,true,true,0⟩
def p_te0311w : Wiring 7 where
  slot := ![2,1,3,4,1,5,1,1,6,7,8]
  back j := match j with
    | 0 => 0
    | 1 => 2
    | 2 => 3
    | 3 => 5
    | 4 => 8
    | 5 => 9
    | 6 => 10
    | _ => 0
  limit := 7

#print axioms k_te0311w
#print axioms p_te0311w

theorem reject_te0311w (h : Marked k_te0311w x) : False := by
  exact Wiring.stop (p:=p_te0311w) (k:=k_te0311w) (fuel:=20)
    (rows:=[0,1,2,3,4,5,6,7,8,9,10]) (raw:=TransferCerts.sys248_reflection_tenth_complete_te0311w_orig)
    (Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel))
    (Pending.from_unit TransferCerts.sys248_reflection_tenth_complete_te0311w_unit_ideal) h
#print axioms reject_te0311w

def k_te0400w : Key := ⟨0,some 2,false,false,0⟩
def p_te0400w : Wiring 9 where
  slot := ![2,4,3,1,5,7,6,1,8,9,10]
  back j := match j with
    | 0 => 0
    | 1 => 2
    | 2 => 1
    | 3 => 4
    | 4 => 6
    | 5 => 5
    | 6 => 8
    | 7 => 9
    | 8 => 10
    | _ => 0
  limit := 9

#print axioms k_te0400w
#print axioms p_te0400w

theorem reject_te0400w (B : Pending.Boundary) (h : Marked k_te0400w x) : False := by
  exact Wiring.stop (p:=p_te0400w) (k:=k_te0400w) (fuel:=2502)
    (rows:=[0,1,2,3,4,5,6,7,8,9,10]) (raw:=Pending.orig252)
    (Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel))
    (B.e252) h
#print axioms reject_te0400w

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection
noncomputable section
set_option maxHeartbeats 66000000
set_option maxRecDepth 68000
variable {K : Type} [Field K] [CharP K 31] {x : Fin 11→K}

def k_te0400b : Key := ⟨0,some 2,false,false,1⟩
def p_te0400b : Wiring 8 where
  slot := ![2,4,3,1,5,7,6,0,1,8,9]
  back j := match j with
    | 0 => 0
    | 1 => 2
    | 2 => 1
    | 3 => 4
    | 4 => 6
    | 5 => 5
    | 6 => 9
    | 7 => 10
    | _ => 0
  limit := 8

#print axioms k_te0400b
#print axioms p_te0400b

theorem reject_te0400b (B : Pending.Boundary) (h : Marked k_te0400b x) : False := by
  exact Wiring.stop (p:=p_te0400b) (k:=k_te0400b) (fuel:=2502)
    (rows:=[0,1,2,3,4,5,6,7,8,9,10]) (raw:=Pending.orig249)
    (Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel))
    (B.e249) h
#print axioms reject_te0400b

def k_te0400g : Key := ⟨0,some 2,false,false,2⟩
def p_te0400g : Wiring 7 where
  slot := ![2,4,3,1,5,7,6,0,0,1,8]
  back j := match j with
    | 0 => 0
    | 1 => 2
    | 2 => 1
    | 3 => 4
    | 4 => 6
    | 5 => 5
    | 6 => 10
    | _ => 0
  limit := 7

#print axioms k_te0400g
#print axioms p_te0400g

theorem reject_te0400g (h : Marked k_te0400g x) : False := by
  exact Wiring.stop (p:=p_te0400g) (k:=k_te0400g) (fuel:=87)
    (rows:=[0,1,2,3,4,5,6,7,8,9,10]) (raw:=TransferCerts.sys250_reflection_tenth_complete_te0400g_orig)
    (Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel))
    (Pending.from_unit TransferCerts.sys250_reflection_tenth_complete_te0400g_unit_ideal) h
#print axioms reject_te0400g

def k_te0400r : Key := ⟨0,some 2,false,false,3⟩
def p_te0400r : Wiring 6 where
  slot := ![2,4,3,1,5,7,6,0,0,0,1]
  back j := match j with
    | 0 => 0
    | 1 => 2
    | 2 => 1
    | 3 => 4
    | 4 => 6
    | 5 => 5
    | _ => 0
  limit := 6

#print axioms k_te0400r
#print axioms p_te0400r

theorem reject_te0400r (h : Marked k_te0400r x) : False := by
  exact Wiring.stop (p:=p_te0400r) (k:=k_te0400r) (fuel:=16)
    (rows:=[1,2,3,4,5,6,7,8,9,10]) (raw:=TransferCerts.sys251_reflection_tenth_complete_te0400r_orig)
    (Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel))
    (Pending.from_unit TransferCerts.sys251_reflection_tenth_complete_te0400r_unit_ideal) h
#print axioms reject_te0400r

def k_te0401g : Key := ⟨0,some 2,false,true,2⟩
def p_te0401g : Wiring 6 where
  slot := ![2,4,3,1,5,6,1,0,0,1,7]
  back j := match j with
    | 0 => 0
    | 1 => 2
    | 2 => 1
    | 3 => 4
    | 4 => 5
    | 5 => 10
    | _ => 0
  limit := 6

#print axioms k_te0401g
#print axioms p_te0401g

theorem reject_te0401g (h : Marked k_te0401g x) : False := by
  exact Wiring.stop (p:=p_te0401g) (k:=k_te0401g) (fuel:=11)
    (rows:=[0,1,2,3,5,6,7,8,9,10]) (raw:=TransferCerts.sys259_reflection_tenth_complete_te0401g_orig)
    (Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel))
    (Pending.from_unit TransferCerts.sys259_reflection_tenth_complete_te0401g_unit_ideal) h
#print axioms reject_te0401g

def k_te0410w : Key := ⟨0,some 2,true,false,0⟩
def p_te0410w : Wiring 8 where
  slot := ![2,4,3,1,1,6,5,1,7,8,9]
  back j := match j with
    | 0 => 0
    | 1 => 2
    | 2 => 1
    | 3 => 6
    | 4 => 5
    | 5 => 8
    | 6 => 9
    | 7 => 10
    | _ => 0
  limit := 8

#print axioms k_te0410w
#print axioms p_te0410w

theorem reject_te0410w (B : Pending.Boundary) (h : Marked k_te0410w x) : False := by
  exact Wiring.stop (p:=p_te0410w) (k:=k_te0410w) (fuel:=393)
    (rows:=[0,1,2,3,4,5,6,7,8,9,10]) (raw:=Pending.orig262)
    (Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel))
    (B.e262) h
#print axioms reject_te0410w

def k_te0410b : Key := ⟨0,some 2,true,false,1⟩
def p_te0410b : Wiring 7 where
  slot := ![2,4,3,1,1,6,5,0,1,7,8]
  back j := match j with
    | 0 => 0
    | 1 => 2
    | 2 => 1
    | 3 => 6
    | 4 => 5
    | 5 => 9
    | 6 => 10
    | _ => 0
  limit := 7

#print axioms k_te0410b
#print axioms p_te0410b

theorem reject_te0410b (B : Pending.Boundary) (h : Marked k_te0410b x) : False := by
  exact Wiring.stop (p:=p_te0410b) (k:=k_te0410b) (fuel:=70)
    (rows:=[0,1,2,3,4,5,6,7,8,9,10]) (raw:=Pending.orig260)
    (Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel))
    (B.e260) h
#print axioms reject_te0410b

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
