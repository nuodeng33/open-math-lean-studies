import SecondPoleLinkPeakDirectionGuard

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection
noncomputable section
set_option maxHeartbeats 66000000
set_option maxRecDepth 68000
variable {K : Type} [Field K] [CharP K 31] {x : Fin 11→K}

def k_te0001r : Key := ⟨0,none,false,true,3⟩
def p_te0001r : Wiring 6 where
  slot := ![2,4,3,5,6,7,1,0,0,0,1]
  back j := match j with
    | 0 => 0
    | 1 => 2
    | 2 => 1
    | 3 => 3
    | 4 => 4
    | 5 => 5
    | _ => 0
  limit := 6

#print axioms k_te0001r
#print axioms p_te0001r

theorem reject_te0001r (h : Marked k_te0001r x) : False := by
  exact Wiring.constant (p:=p_te0001r) (d:=k_te0001r) 7 6 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te0001r

def k_te0010g : Key := ⟨0,none,true,false,2⟩
def p_te0010g : Wiring 7 where
  slot := ![2,4,3,5,1,7,6,0,0,1,8]
  back j := match j with
    | 0 => 0
    | 1 => 2
    | 2 => 1
    | 3 => 3
    | 4 => 6
    | 5 => 5
    | 6 => 10
    | _ => 0
  limit := 7

#print axioms k_te0010g
#print axioms p_te0010g

theorem reject_te0010g (h : Marked k_te0010g x) : False := by
  exact Wiring.constant (p:=p_te0010g) (d:=k_te0010g) 19 2 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te0010g

def k_te0011g : Key := ⟨0,none,true,true,2⟩
def p_te0011g : Wiring 6 where
  slot := ![2,4,3,5,1,6,1,0,0,1,7]
  back j := match j with
    | 0 => 0
    | 1 => 2
    | 2 => 1
    | 3 => 3
    | 4 => 5
    | 5 => 10
    | _ => 0
  limit := 6

#print axioms k_te0011g
#print axioms p_te0011g

theorem reject_te0011g (h : Marked k_te0011g x) : False := by
  exact Wiring.constant (p:=p_te0011g) (d:=k_te0011g) 19 2 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te0011g

def k_te0011r : Key := ⟨0,none,true,true,3⟩
def p_te0011r : Wiring 5 where
  slot := ![2,4,3,5,1,6,1,0,0,0,1]
  back j := match j with
    | 0 => 0
    | 1 => 2
    | 2 => 1
    | 3 => 3
    | 4 => 5
    | _ => 0
  limit := 5

#print axioms k_te0011r
#print axioms p_te0011r

theorem reject_te0011r (h : Marked k_te0011r x) : False := by
  exact Wiring.constant (p:=p_te0011r) (d:=k_te0011r) 7 6 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te0011r

def k_te0101r : Key := ⟨0,some 0,false,true,3⟩
def p_te0101r : Wiring 5 where
  slot := ![1,3,2,4,5,6,1,0,0,0,1]
  back j := match j with
    | 0 => 2
    | 1 => 1
    | 2 => 3
    | 3 => 4
    | 4 => 5
    | _ => 0
  limit := 5

#print axioms k_te0101r
#print axioms p_te0101r

theorem reject_te0101r (h : Marked k_te0101r x) : False := by
  exact Wiring.constant (p:=p_te0101r) (d:=k_te0101r) 7 6 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te0101r

def k_te0110g : Key := ⟨0,some 0,true,false,2⟩
def p_te0110g : Wiring 6 where
  slot := ![1,3,2,4,1,6,5,0,0,1,7]
  back j := match j with
    | 0 => 2
    | 1 => 1
    | 2 => 3
    | 3 => 6
    | 4 => 5
    | 5 => 10
    | _ => 0
  limit := 6

#print axioms k_te0110g
#print axioms p_te0110g

theorem reject_te0110g (h : Marked k_te0110g x) : False := by
  exact Wiring.constant (p:=p_te0110g) (d:=k_te0110g) 19 2 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te0110g

def k_te0111g : Key := ⟨0,some 0,true,true,2⟩
def p_te0111g : Wiring 5 where
  slot := ![1,3,2,4,1,5,1,0,0,1,6]
  back j := match j with
    | 0 => 2
    | 1 => 1
    | 2 => 3
    | 3 => 5
    | 4 => 10
    | _ => 0
  limit := 5

#print axioms k_te0111g
#print axioms p_te0111g

theorem reject_te0111g (h : Marked k_te0111g x) : False := by
  exact Wiring.constant (p:=p_te0111g) (d:=k_te0111g) 19 2 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te0111g

def k_te0111r : Key := ⟨0,some 0,true,true,3⟩
def p_te0111r : Wiring 4 where
  slot := ![1,3,2,4,1,5,1,0,0,0,1]
  back j := match j with
    | 0 => 2
    | 1 => 1
    | 2 => 3
    | 3 => 5
    | _ => 0
  limit := 4

#print axioms k_te0111r
#print axioms p_te0111r

theorem reject_te0111r (h : Marked k_te0111r x) : False := by
  exact Wiring.constant (p:=p_te0111r) (d:=k_te0111r) 7 6 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te0111r

def k_te0300r : Key := ⟨0,some 1,false,false,3⟩
def p_te0300r : Wiring 6 where
  slot := ![2,1,3,4,5,7,6,0,0,0,1]
  back j := match j with
    | 0 => 0
    | 1 => 2
    | 2 => 3
    | 3 => 4
    | 4 => 6
    | 5 => 5
    | _ => 0
  limit := 6

#print axioms k_te0300r
#print axioms p_te0300r

theorem reject_te0300r (h : Marked k_te0300r x) : False := by
  exact Wiring.constant (p:=p_te0300r) (d:=k_te0300r) 12 2 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te0300r

def k_te0301b : Key := ⟨0,some 1,false,true,1⟩
def p_te0301b : Wiring 7 where
  slot := ![2,1,3,4,5,6,1,0,1,7,8]
  back j := match j with
    | 0 => 0
    | 1 => 2
    | 2 => 3
    | 3 => 4
    | 4 => 5
    | 5 => 9
    | 6 => 10
    | _ => 0
  limit := 7

#print axioms k_te0301b
#print axioms p_te0301b

theorem reject_te0301b (h : Marked k_te0301b x) : False := by
  exact Wiring.constant (p:=p_te0301b) (d:=k_te0301b) 15 4 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te0301b

def k_te0301r : Key := ⟨0,some 1,false,true,3⟩
def p_te0301r : Wiring 5 where
  slot := ![2,1,3,4,5,6,1,0,0,0,1]
  back j := match j with
    | 0 => 0
    | 1 => 2
    | 2 => 3
    | 3 => 4
    | 4 => 5
    | _ => 0
  limit := 5

#print axioms k_te0301r
#print axioms p_te0301r

theorem reject_te0301r (h : Marked k_te0301r x) : False := by
  exact Wiring.constant (p:=p_te0301r) (d:=k_te0301r) 12 2 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te0301r

def k_te0310g : Key := ⟨0,some 1,true,false,2⟩
def p_te0310g : Wiring 6 where
  slot := ![2,1,3,4,1,6,5,0,0,1,7]
  back j := match j with
    | 0 => 0
    | 1 => 2
    | 2 => 3
    | 3 => 6
    | 4 => 5
    | 5 => 10
    | _ => 0
  limit := 6

#print axioms k_te0310g
#print axioms p_te0310g

theorem reject_te0310g (h : Marked k_te0310g x) : False := by
  exact Wiring.constant (p:=p_te0310g) (d:=k_te0310g) 19 2 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te0310g

def k_te0311b : Key := ⟨0,some 1,true,true,1⟩
def p_te0311b : Wiring 6 where
  slot := ![2,1,3,4,1,5,1,0,1,6,7]
  back j := match j with
    | 0 => 0
    | 1 => 2
    | 2 => 3
    | 3 => 5
    | 4 => 9
    | 5 => 10
    | _ => 0
  limit := 6

#print axioms k_te0311b
#print axioms p_te0311b

theorem reject_te0311b (h : Marked k_te0311b x) : False := by
  exact Wiring.constant (p:=p_te0311b) (d:=k_te0311b) 15 4 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te0311b

def k_te0311g : Key := ⟨0,some 1,true,true,2⟩
def p_te0311g : Wiring 5 where
  slot := ![2,1,3,4,1,5,1,0,0,1,6]
  back j := match j with
    | 0 => 0
    | 1 => 2
    | 2 => 3
    | 3 => 5
    | 4 => 10
    | _ => 0
  limit := 5

#print axioms k_te0311g
#print axioms p_te0311g

theorem reject_te0311g (h : Marked k_te0311g x) : False := by
  exact Wiring.constant (p:=p_te0311g) (d:=k_te0311g) 19 2 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te0311g

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection
noncomputable section
set_option maxHeartbeats 66000000
set_option maxRecDepth 68000
variable {K : Type} [Field K] [CharP K 31] {x : Fin 11→K}

def k_te0311r : Key := ⟨0,some 1,true,true,3⟩
def p_te0311r : Wiring 4 where
  slot := ![2,1,3,4,1,5,1,0,0,0,1]
  back j := match j with
    | 0 => 0
    | 1 => 2
    | 2 => 3
    | 3 => 5
    | _ => 0
  limit := 4

#print axioms k_te0311r
#print axioms p_te0311r

theorem reject_te0311r (h : Marked k_te0311r x) : False := by
  exact Wiring.constant (p:=p_te0311r) (d:=k_te0311r) 7 6 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te0311r

def k_te0401r : Key := ⟨0,some 2,false,true,3⟩
def p_te0401r : Wiring 5 where
  slot := ![2,4,3,1,5,6,1,0,0,0,1]
  back j := match j with
    | 0 => 0
    | 1 => 2
    | 2 => 1
    | 3 => 4
    | 4 => 5
    | _ => 0
  limit := 5

#print axioms k_te0401r
#print axioms p_te0401r

theorem reject_te0401r (h : Marked k_te0401r x) : False := by
  exact Wiring.constant (p:=p_te0401r) (d:=k_te0401r) 7 6 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te0401r

def k_te0410g : Key := ⟨0,some 2,true,false,2⟩
def p_te0410g : Wiring 6 where
  slot := ![2,4,3,1,1,6,5,0,0,1,7]
  back j := match j with
    | 0 => 0
    | 1 => 2
    | 2 => 1
    | 3 => 6
    | 4 => 5
    | 5 => 10
    | _ => 0
  limit := 6

#print axioms k_te0410g
#print axioms p_te0410g

theorem reject_te0410g (h : Marked k_te0410g x) : False := by
  exact Wiring.constant (p:=p_te0410g) (d:=k_te0410g) 19 2 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te0410g

def k_te0411g : Key := ⟨0,some 2,true,true,2⟩
def p_te0411g : Wiring 5 where
  slot := ![2,4,3,1,1,5,1,0,0,1,6]
  back j := match j with
    | 0 => 0
    | 1 => 2
    | 2 => 1
    | 3 => 5
    | 4 => 10
    | _ => 0
  limit := 5

#print axioms k_te0411g
#print axioms p_te0411g

theorem reject_te0411g (h : Marked k_te0411g x) : False := by
  exact Wiring.constant (p:=p_te0411g) (d:=k_te0411g) 19 2 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te0411g

def k_te0411r : Key := ⟨0,some 2,true,true,3⟩
def p_te0411r : Wiring 4 where
  slot := ![2,4,3,1,1,5,1,0,0,0,1]
  back j := match j with
    | 0 => 0
    | 1 => 2
    | 2 => 1
    | 3 => 5
    | _ => 0
  limit := 4

#print axioms k_te0411r
#print axioms p_te0411r

theorem reject_te0411r (h : Marked k_te0411r x) : False := by
  exact Wiring.constant (p:=p_te0411r) (d:=k_te0411r) 7 6 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te0411r

def k_te1000g : Key := ⟨1,none,false,false,2⟩
def p_te1000g : Wiring 7 where
  slot := ![2,3,1,4,5,7,6,0,0,1,8]
  back j := match j with
    | 0 => 0
    | 1 => 1
    | 2 => 3
    | 3 => 4
    | 4 => 6
    | 5 => 5
    | 6 => 10
    | _ => 0
  limit := 7

#print axioms k_te1000g
#print axioms p_te1000g

theorem reject_te1000g (h : Marked k_te1000g x) : False := by
  exact Wiring.constant (p:=p_te1000g) (d:=k_te1000g) 23 0 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te1000g

def k_te1001g : Key := ⟨1,none,false,true,2⟩
def p_te1001g : Wiring 6 where
  slot := ![2,3,1,4,5,6,1,0,0,1,7]
  back j := match j with
    | 0 => 0
    | 1 => 1
    | 2 => 3
    | 3 => 4
    | 4 => 5
    | 5 => 10
    | _ => 0
  limit := 6

#print axioms k_te1001g
#print axioms p_te1001g

theorem reject_te1001g (h : Marked k_te1001g x) : False := by
  exact Wiring.constant (p:=p_te1001g) (d:=k_te1001g) 23 0 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te1001g

def k_te1001r : Key := ⟨1,none,false,true,3⟩
def p_te1001r : Wiring 5 where
  slot := ![2,3,1,4,5,6,1,0,0,0,1]
  back j := match j with
    | 0 => 0
    | 1 => 1
    | 2 => 3
    | 3 => 4
    | 4 => 5
    | _ => 0
  limit := 5

#print axioms k_te1001r
#print axioms p_te1001r

theorem reject_te1001r (h : Marked k_te1001r x) : False := by
  exact Wiring.constant (p:=p_te1001r) (d:=k_te1001r) 7 6 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te1001r

def k_te1010w : Key := ⟨1,none,true,false,0⟩
def p_te1010w : Wiring 8 where
  slot := ![2,3,1,4,1,6,5,1,7,8,9]
  back j := match j with
    | 0 => 0
    | 1 => 1
    | 2 => 3
    | 3 => 6
    | 4 => 5
    | 5 => 8
    | 6 => 9
    | 7 => 10
    | _ => 0
  limit := 8

#print axioms k_te1010w
#print axioms p_te1010w

theorem reject_te1010w (h : Marked k_te1010w x) : False := by
  exact Wiring.constant (p:=p_te1010w) (d:=k_te1010w) 19 1 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te1010w

def k_te1010b : Key := ⟨1,none,true,false,1⟩
def p_te1010b : Wiring 7 where
  slot := ![2,3,1,4,1,6,5,0,1,7,8]
  back j := match j with
    | 0 => 0
    | 1 => 1
    | 2 => 3
    | 3 => 6
    | 4 => 5
    | 5 => 9
    | 6 => 10
    | _ => 0
  limit := 7

#print axioms k_te1010b
#print axioms p_te1010b

theorem reject_te1010b (h : Marked k_te1010b x) : False := by
  exact Wiring.constant (p:=p_te1010b) (d:=k_te1010b) 19 1 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te1010b

def k_te1010g : Key := ⟨1,none,true,false,2⟩
def p_te1010g : Wiring 6 where
  slot := ![2,3,1,4,1,6,5,0,0,1,7]
  back j := match j with
    | 0 => 0
    | 1 => 1
    | 2 => 3
    | 3 => 6
    | 4 => 5
    | 5 => 10
    | _ => 0
  limit := 6

#print axioms k_te1010g
#print axioms p_te1010g

theorem reject_te1010g (h : Marked k_te1010g x) : False := by
  exact Wiring.constant (p:=p_te1010g) (d:=k_te1010g) 23 0 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te1010g

def k_te1010r : Key := ⟨1,none,true,false,3⟩
def p_te1010r : Wiring 5 where
  slot := ![2,3,1,4,1,6,5,0,0,0,1]
  back j := match j with
    | 0 => 0
    | 1 => 1
    | 2 => 3
    | 3 => 6
    | 4 => 5
    | _ => 0
  limit := 5

#print axioms k_te1010r
#print axioms p_te1010r

theorem reject_te1010r (h : Marked k_te1010r x) : False := by
  exact Wiring.constant (p:=p_te1010r) (d:=k_te1010r) 19 1 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te1010r

def k_te1011w : Key := ⟨1,none,true,true,0⟩
def p_te1011w : Wiring 7 where
  slot := ![2,3,1,4,1,5,1,1,6,7,8]
  back j := match j with
    | 0 => 0
    | 1 => 1
    | 2 => 3
    | 3 => 5
    | 4 => 8
    | 5 => 9
    | 6 => 10
    | _ => 0
  limit := 7

#print axioms k_te1011w
#print axioms p_te1011w

theorem reject_te1011w (h : Marked k_te1011w x) : False := by
  exact Wiring.constant (p:=p_te1011w) (d:=k_te1011w) 19 1 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te1011w

def k_te1011b : Key := ⟨1,none,true,true,1⟩
def p_te1011b : Wiring 6 where
  slot := ![2,3,1,4,1,5,1,0,1,6,7]
  back j := match j with
    | 0 => 0
    | 1 => 1
    | 2 => 3
    | 3 => 5
    | 4 => 9
    | 5 => 10
    | _ => 0
  limit := 6

#print axioms k_te1011b
#print axioms p_te1011b

theorem reject_te1011b (h : Marked k_te1011b x) : False := by
  exact Wiring.constant (p:=p_te1011b) (d:=k_te1011b) 19 1 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te1011b

def k_te1011g : Key := ⟨1,none,true,true,2⟩
def p_te1011g : Wiring 5 where
  slot := ![2,3,1,4,1,5,1,0,0,1,6]
  back j := match j with
    | 0 => 0
    | 1 => 1
    | 2 => 3
    | 3 => 5
    | 4 => 10
    | _ => 0
  limit := 5

#print axioms k_te1011g
#print axioms p_te1011g

theorem reject_te1011g (h : Marked k_te1011g x) : False := by
  exact Wiring.constant (p:=p_te1011g) (d:=k_te1011g) 23 0 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te1011g

def k_te1011r : Key := ⟨1,none,true,true,3⟩
def p_te1011r : Wiring 4 where
  slot := ![2,3,1,4,1,5,1,0,0,0,1]
  back j := match j with
    | 0 => 0
    | 1 => 1
    | 2 => 3
    | 3 => 5
    | _ => 0
  limit := 4

#print axioms k_te1011r
#print axioms p_te1011r

theorem reject_te1011r (h : Marked k_te1011r x) : False := by
  exact Wiring.constant (p:=p_te1011r) (d:=k_te1011r) 19 1 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te1011r

def k_te1100g : Key := ⟨1,some 0,false,false,2⟩
def p_te1100g : Wiring 6 where
  slot := ![1,2,1,3,4,6,5,0,0,1,7]
  back j := match j with
    | 0 => 1
    | 1 => 3
    | 2 => 4
    | 3 => 6
    | 4 => 5
    | 5 => 10
    | _ => 0
  limit := 6

#print axioms k_te1100g
#print axioms p_te1100g

theorem reject_te1100g (h : Marked k_te1100g x) : False := by
  exact Wiring.constant (p:=p_te1100g) (d:=k_te1100g) 23 0 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te1100g

def k_te1101g : Key := ⟨1,some 0,false,true,2⟩
def p_te1101g : Wiring 5 where
  slot := ![1,2,1,3,4,5,1,0,0,1,6]
  back j := match j with
    | 0 => 1
    | 1 => 3
    | 2 => 4
    | 3 => 5
    | 4 => 10
    | _ => 0
  limit := 5

#print axioms k_te1101g
#print axioms p_te1101g

theorem reject_te1101g (h : Marked k_te1101g x) : False := by
  exact Wiring.constant (p:=p_te1101g) (d:=k_te1101g) 23 0 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te1101g

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection
noncomputable section
set_option maxHeartbeats 66000000
set_option maxRecDepth 68000
variable {K : Type} [Field K] [CharP K 31] {x : Fin 11→K}

def k_te1101r : Key := ⟨1,some 0,false,true,3⟩
def p_te1101r : Wiring 4 where
  slot := ![1,2,1,3,4,5,1,0,0,0,1]
  back j := match j with
    | 0 => 1
    | 1 => 3
    | 2 => 4
    | 3 => 5
    | _ => 0
  limit := 4

#print axioms k_te1101r
#print axioms p_te1101r

theorem reject_te1101r (h : Marked k_te1101r x) : False := by
  exact Wiring.constant (p:=p_te1101r) (d:=k_te1101r) 7 6 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te1101r

def k_te1110w : Key := ⟨1,some 0,true,false,0⟩
def p_te1110w : Wiring 7 where
  slot := ![1,2,1,3,1,5,4,1,6,7,8]
  back j := match j with
    | 0 => 1
    | 1 => 3
    | 2 => 6
    | 3 => 5
    | 4 => 8
    | 5 => 9
    | 6 => 10
    | _ => 0
  limit := 7

#print axioms k_te1110w
#print axioms p_te1110w

theorem reject_te1110w (h : Marked k_te1110w x) : False := by
  exact Wiring.constant (p:=p_te1110w) (d:=k_te1110w) 19 1 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te1110w

def k_te1110b : Key := ⟨1,some 0,true,false,1⟩
def p_te1110b : Wiring 6 where
  slot := ![1,2,1,3,1,5,4,0,1,6,7]
  back j := match j with
    | 0 => 1
    | 1 => 3
    | 2 => 6
    | 3 => 5
    | 4 => 9
    | 5 => 10
    | _ => 0
  limit := 6

#print axioms k_te1110b
#print axioms p_te1110b

theorem reject_te1110b (h : Marked k_te1110b x) : False := by
  exact Wiring.constant (p:=p_te1110b) (d:=k_te1110b) 19 1 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te1110b

def k_te1110g : Key := ⟨1,some 0,true,false,2⟩
def p_te1110g : Wiring 5 where
  slot := ![1,2,1,3,1,5,4,0,0,1,6]
  back j := match j with
    | 0 => 1
    | 1 => 3
    | 2 => 6
    | 3 => 5
    | 4 => 10
    | _ => 0
  limit := 5

#print axioms k_te1110g
#print axioms p_te1110g

theorem reject_te1110g (h : Marked k_te1110g x) : False := by
  exact Wiring.constant (p:=p_te1110g) (d:=k_te1110g) 23 0 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te1110g

def k_te1110r : Key := ⟨1,some 0,true,false,3⟩
def p_te1110r : Wiring 4 where
  slot := ![1,2,1,3,1,5,4,0,0,0,1]
  back j := match j with
    | 0 => 1
    | 1 => 3
    | 2 => 6
    | 3 => 5
    | _ => 0
  limit := 4

#print axioms k_te1110r
#print axioms p_te1110r

theorem reject_te1110r (h : Marked k_te1110r x) : False := by
  exact Wiring.constant (p:=p_te1110r) (d:=k_te1110r) 19 1 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te1110r

def k_te1111w : Key := ⟨1,some 0,true,true,0⟩
def p_te1111w : Wiring 6 where
  slot := ![1,2,1,3,1,4,1,1,5,6,7]
  back j := match j with
    | 0 => 1
    | 1 => 3
    | 2 => 5
    | 3 => 8
    | 4 => 9
    | 5 => 10
    | _ => 0
  limit := 6

#print axioms k_te1111w
#print axioms p_te1111w

theorem reject_te1111w (h : Marked k_te1111w x) : False := by
  exact Wiring.constant (p:=p_te1111w) (d:=k_te1111w) 19 1 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te1111w

def k_te1111b : Key := ⟨1,some 0,true,true,1⟩
def p_te1111b : Wiring 5 where
  slot := ![1,2,1,3,1,4,1,0,1,5,6]
  back j := match j with
    | 0 => 1
    | 1 => 3
    | 2 => 5
    | 3 => 9
    | 4 => 10
    | _ => 0
  limit := 5

#print axioms k_te1111b
#print axioms p_te1111b

theorem reject_te1111b (h : Marked k_te1111b x) : False := by
  exact Wiring.constant (p:=p_te1111b) (d:=k_te1111b) 19 1 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te1111b

def k_te1111g : Key := ⟨1,some 0,true,true,2⟩
def p_te1111g : Wiring 4 where
  slot := ![1,2,1,3,1,4,1,0,0,1,5]
  back j := match j with
    | 0 => 1
    | 1 => 3
    | 2 => 5
    | 3 => 10
    | _ => 0
  limit := 4

#print axioms k_te1111g
#print axioms p_te1111g

theorem reject_te1111g (h : Marked k_te1111g x) : False := by
  exact Wiring.constant (p:=p_te1111g) (d:=k_te1111g) 23 0 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te1111g

def k_te1111r : Key := ⟨1,some 0,true,true,3⟩
def p_te1111r : Wiring 3 where
  slot := ![1,2,1,3,1,4,1,0,0,0,1]
  back j := match j with
    | 0 => 1
    | 1 => 3
    | 2 => 5
    | _ => 0
  limit := 3

#print axioms k_te1111r
#print axioms p_te1111r

theorem reject_te1111r (h : Marked k_te1111r x) : False := by
  exact Wiring.constant (p:=p_te1111r) (d:=k_te1111r) 19 1 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te1111r

def k_te1300g : Key := ⟨1,some 1,false,false,2⟩
def p_te1300g : Wiring 6 where
  slot := ![2,1,1,3,4,6,5,0,0,1,7]
  back j := match j with
    | 0 => 0
    | 1 => 3
    | 2 => 4
    | 3 => 6
    | 4 => 5
    | 5 => 10
    | _ => 0
  limit := 6

#print axioms k_te1300g
#print axioms p_te1300g

theorem reject_te1300g (h : Marked k_te1300g x) : False := by
  exact Wiring.constant (p:=p_te1300g) (d:=k_te1300g) 23 0 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te1300g

def k_te1300r : Key := ⟨1,some 1,false,false,3⟩
def p_te1300r : Wiring 5 where
  slot := ![2,1,1,3,4,6,5,0,0,0,1]
  back j := match j with
    | 0 => 0
    | 1 => 3
    | 2 => 4
    | 3 => 6
    | 4 => 5
    | _ => 0
  limit := 5

#print axioms k_te1300r
#print axioms p_te1300r

theorem reject_te1300r (h : Marked k_te1300r x) : False := by
  exact Wiring.constant (p:=p_te1300r) (d:=k_te1300r) 12 2 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te1300r

def k_te1301g : Key := ⟨1,some 1,false,true,2⟩
def p_te1301g : Wiring 5 where
  slot := ![2,1,1,3,4,5,1,0,0,1,6]
  back j := match j with
    | 0 => 0
    | 1 => 3
    | 2 => 4
    | 3 => 5
    | 4 => 10
    | _ => 0
  limit := 5

#print axioms k_te1301g
#print axioms p_te1301g

theorem reject_te1301g (h : Marked k_te1301g x) : False := by
  exact Wiring.constant (p:=p_te1301g) (d:=k_te1301g) 23 0 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te1301g

def k_te1301r : Key := ⟨1,some 1,false,true,3⟩
def p_te1301r : Wiring 4 where
  slot := ![2,1,1,3,4,5,1,0,0,0,1]
  back j := match j with
    | 0 => 0
    | 1 => 3
    | 2 => 4
    | 3 => 5
    | _ => 0
  limit := 4

#print axioms k_te1301r
#print axioms p_te1301r

theorem reject_te1301r (h : Marked k_te1301r x) : False := by
  exact Wiring.constant (p:=p_te1301r) (d:=k_te1301r) 12 2 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te1301r

def k_te1310w : Key := ⟨1,some 1,true,false,0⟩
def p_te1310w : Wiring 7 where
  slot := ![2,1,1,3,1,5,4,1,6,7,8]
  back j := match j with
    | 0 => 0
    | 1 => 3
    | 2 => 6
    | 3 => 5
    | 4 => 8
    | 5 => 9
    | 6 => 10
    | _ => 0
  limit := 7

#print axioms k_te1310w
#print axioms p_te1310w

theorem reject_te1310w (h : Marked k_te1310w x) : False := by
  exact Wiring.constant (p:=p_te1310w) (d:=k_te1310w) 19 1 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te1310w

def k_te1310b : Key := ⟨1,some 1,true,false,1⟩
def p_te1310b : Wiring 6 where
  slot := ![2,1,1,3,1,5,4,0,1,6,7]
  back j := match j with
    | 0 => 0
    | 1 => 3
    | 2 => 6
    | 3 => 5
    | 4 => 9
    | 5 => 10
    | _ => 0
  limit := 6

#print axioms k_te1310b
#print axioms p_te1310b

theorem reject_te1310b (h : Marked k_te1310b x) : False := by
  exact Wiring.constant (p:=p_te1310b) (d:=k_te1310b) 19 1 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te1310b

def k_te1310g : Key := ⟨1,some 1,true,false,2⟩
def p_te1310g : Wiring 5 where
  slot := ![2,1,1,3,1,5,4,0,0,1,6]
  back j := match j with
    | 0 => 0
    | 1 => 3
    | 2 => 6
    | 3 => 5
    | 4 => 10
    | _ => 0
  limit := 5

#print axioms k_te1310g
#print axioms p_te1310g

theorem reject_te1310g (h : Marked k_te1310g x) : False := by
  exact Wiring.constant (p:=p_te1310g) (d:=k_te1310g) 23 0 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te1310g

def k_te1310r : Key := ⟨1,some 1,true,false,3⟩
def p_te1310r : Wiring 4 where
  slot := ![2,1,1,3,1,5,4,0,0,0,1]
  back j := match j with
    | 0 => 0
    | 1 => 3
    | 2 => 6
    | 3 => 5
    | _ => 0
  limit := 4

#print axioms k_te1310r
#print axioms p_te1310r

theorem reject_te1310r (h : Marked k_te1310r x) : False := by
  exact Wiring.constant (p:=p_te1310r) (d:=k_te1310r) 19 1 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te1310r

def k_te1311w : Key := ⟨1,some 1,true,true,0⟩
def p_te1311w : Wiring 6 where
  slot := ![2,1,1,3,1,4,1,1,5,6,7]
  back j := match j with
    | 0 => 0
    | 1 => 3
    | 2 => 5
    | 3 => 8
    | 4 => 9
    | 5 => 10
    | _ => 0
  limit := 6

#print axioms k_te1311w
#print axioms p_te1311w

theorem reject_te1311w (h : Marked k_te1311w x) : False := by
  exact Wiring.constant (p:=p_te1311w) (d:=k_te1311w) 19 1 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te1311w

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
