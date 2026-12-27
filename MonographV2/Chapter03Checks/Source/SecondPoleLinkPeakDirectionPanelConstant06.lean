import SecondPoleLinkPeakDirectionGuard

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection
noncomputable section
set_option maxHeartbeats 66000000
set_option maxRecDepth 68000
variable {K : Type} [Field K] [CharP K 31] {x : Fin 11→K}

def k_te1311b : Key := ⟨1,some 1,true,true,1⟩
def p_te1311b : Wiring 5 where
  slot := ![2,1,1,3,1,4,1,0,1,5,6]
  back j := match j with
    | 0 => 0
    | 1 => 3
    | 2 => 5
    | 3 => 9
    | 4 => 10
    | _ => 0
  limit := 5

#print axioms k_te1311b
#print axioms p_te1311b

theorem reject_te1311b (h : Marked k_te1311b x) : False := by
  exact Wiring.constant (p:=p_te1311b) (d:=k_te1311b) 19 1 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te1311b

def k_te1311g : Key := ⟨1,some 1,true,true,2⟩
def p_te1311g : Wiring 4 where
  slot := ![2,1,1,3,1,4,1,0,0,1,5]
  back j := match j with
    | 0 => 0
    | 1 => 3
    | 2 => 5
    | 3 => 10
    | _ => 0
  limit := 4

#print axioms k_te1311g
#print axioms p_te1311g

theorem reject_te1311g (h : Marked k_te1311g x) : False := by
  exact Wiring.constant (p:=p_te1311g) (d:=k_te1311g) 23 0 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te1311g

def k_te1311r : Key := ⟨1,some 1,true,true,3⟩
def p_te1311r : Wiring 3 where
  slot := ![2,1,1,3,1,4,1,0,0,0,1]
  back j := match j with
    | 0 => 0
    | 1 => 3
    | 2 => 5
    | _ => 0
  limit := 3

#print axioms k_te1311r
#print axioms p_te1311r

theorem reject_te1311r (h : Marked k_te1311r x) : False := by
  exact Wiring.constant (p:=p_te1311r) (d:=k_te1311r) 19 1 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te1311r

def k_te1400g : Key := ⟨1,some 2,false,false,2⟩
def p_te1400g : Wiring 6 where
  slot := ![2,3,1,1,4,6,5,0,0,1,7]
  back j := match j with
    | 0 => 0
    | 1 => 1
    | 2 => 4
    | 3 => 6
    | 4 => 5
    | 5 => 10
    | _ => 0
  limit := 6

#print axioms k_te1400g
#print axioms p_te1400g

theorem reject_te1400g (h : Marked k_te1400g x) : False := by
  exact Wiring.constant (p:=p_te1400g) (d:=k_te1400g) 23 0 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te1400g

def k_te1401g : Key := ⟨1,some 2,false,true,2⟩
def p_te1401g : Wiring 5 where
  slot := ![2,3,1,1,4,5,1,0,0,1,6]
  back j := match j with
    | 0 => 0
    | 1 => 1
    | 2 => 4
    | 3 => 5
    | 4 => 10
    | _ => 0
  limit := 5

#print axioms k_te1401g
#print axioms p_te1401g

theorem reject_te1401g (h : Marked k_te1401g x) : False := by
  exact Wiring.constant (p:=p_te1401g) (d:=k_te1401g) 23 0 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te1401g

def k_te1401r : Key := ⟨1,some 2,false,true,3⟩
def p_te1401r : Wiring 4 where
  slot := ![2,3,1,1,4,5,1,0,0,0,1]
  back j := match j with
    | 0 => 0
    | 1 => 1
    | 2 => 4
    | 3 => 5
    | _ => 0
  limit := 4

#print axioms k_te1401r
#print axioms p_te1401r

theorem reject_te1401r (h : Marked k_te1401r x) : False := by
  exact Wiring.constant (p:=p_te1401r) (d:=k_te1401r) 7 6 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te1401r

def k_te1410w : Key := ⟨1,some 2,true,false,0⟩
def p_te1410w : Wiring 7 where
  slot := ![2,3,1,1,1,5,4,1,6,7,8]
  back j := match j with
    | 0 => 0
    | 1 => 1
    | 2 => 6
    | 3 => 5
    | 4 => 8
    | 5 => 9
    | 6 => 10
    | _ => 0
  limit := 7

#print axioms k_te1410w
#print axioms p_te1410w

theorem reject_te1410w (h : Marked k_te1410w x) : False := by
  exact Wiring.constant (p:=p_te1410w) (d:=k_te1410w) 19 1 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te1410w

def k_te1410b : Key := ⟨1,some 2,true,false,1⟩
def p_te1410b : Wiring 6 where
  slot := ![2,3,1,1,1,5,4,0,1,6,7]
  back j := match j with
    | 0 => 0
    | 1 => 1
    | 2 => 6
    | 3 => 5
    | 4 => 9
    | 5 => 10
    | _ => 0
  limit := 6

#print axioms k_te1410b
#print axioms p_te1410b

theorem reject_te1410b (h : Marked k_te1410b x) : False := by
  exact Wiring.constant (p:=p_te1410b) (d:=k_te1410b) 19 1 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te1410b

def k_te1410g : Key := ⟨1,some 2,true,false,2⟩
def p_te1410g : Wiring 5 where
  slot := ![2,3,1,1,1,5,4,0,0,1,6]
  back j := match j with
    | 0 => 0
    | 1 => 1
    | 2 => 6
    | 3 => 5
    | 4 => 10
    | _ => 0
  limit := 5

#print axioms k_te1410g
#print axioms p_te1410g

theorem reject_te1410g (h : Marked k_te1410g x) : False := by
  exact Wiring.constant (p:=p_te1410g) (d:=k_te1410g) 23 0 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te1410g

def k_te1410r : Key := ⟨1,some 2,true,false,3⟩
def p_te1410r : Wiring 4 where
  slot := ![2,3,1,1,1,5,4,0,0,0,1]
  back j := match j with
    | 0 => 0
    | 1 => 1
    | 2 => 6
    | 3 => 5
    | _ => 0
  limit := 4

#print axioms k_te1410r
#print axioms p_te1410r

theorem reject_te1410r (h : Marked k_te1410r x) : False := by
  exact Wiring.constant (p:=p_te1410r) (d:=k_te1410r) 19 1 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te1410r

def k_te1411w : Key := ⟨1,some 2,true,true,0⟩
def p_te1411w : Wiring 6 where
  slot := ![2,3,1,1,1,4,1,1,5,6,7]
  back j := match j with
    | 0 => 0
    | 1 => 1
    | 2 => 5
    | 3 => 8
    | 4 => 9
    | 5 => 10
    | _ => 0
  limit := 6

#print axioms k_te1411w
#print axioms p_te1411w

theorem reject_te1411w (h : Marked k_te1411w x) : False := by
  exact Wiring.constant (p:=p_te1411w) (d:=k_te1411w) 19 1 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te1411w

def k_te1411b : Key := ⟨1,some 2,true,true,1⟩
def p_te1411b : Wiring 5 where
  slot := ![2,3,1,1,1,4,1,0,1,5,6]
  back j := match j with
    | 0 => 0
    | 1 => 1
    | 2 => 5
    | 3 => 9
    | 4 => 10
    | _ => 0
  limit := 5

#print axioms k_te1411b
#print axioms p_te1411b

theorem reject_te1411b (h : Marked k_te1411b x) : False := by
  exact Wiring.constant (p:=p_te1411b) (d:=k_te1411b) 19 1 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te1411b

def k_te1411g : Key := ⟨1,some 2,true,true,2⟩
def p_te1411g : Wiring 4 where
  slot := ![2,3,1,1,1,4,1,0,0,1,5]
  back j := match j with
    | 0 => 0
    | 1 => 1
    | 2 => 5
    | 3 => 10
    | _ => 0
  limit := 4

#print axioms k_te1411g
#print axioms p_te1411g

theorem reject_te1411g (h : Marked k_te1411g x) : False := by
  exact Wiring.constant (p:=p_te1411g) (d:=k_te1411g) 23 0 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te1411g

def k_te1411r : Key := ⟨1,some 2,true,true,3⟩
def p_te1411r : Wiring 3 where
  slot := ![2,3,1,1,1,4,1,0,0,0,1]
  back j := match j with
    | 0 => 0
    | 1 => 1
    | 2 => 5
    | _ => 0
  limit := 3

#print axioms k_te1411r
#print axioms p_te1411r

theorem reject_te1411r (h : Marked k_te1411r x) : False := by
  exact Wiring.constant (p:=p_te1411r) (d:=k_te1411r) 19 1 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te1411r

def k_te2000r : Key := ⟨2,none,false,false,3⟩
def p_te2000r : Wiring 5 where
  slot := ![2,3,0,4,5,1,6,0,0,0,1]
  back j := match j with
    | 0 => 0
    | 1 => 1
    | 2 => 3
    | 3 => 4
    | 4 => 6
    | _ => 0
  limit := 5

#print axioms k_te2000r
#print axioms p_te2000r

theorem reject_te2000r (h : Marked k_te2000r x) : False := by
  exact Wiring.constant (p:=p_te2000r) (d:=k_te2000r) 7 4 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te2000r

def k_te2001w : Key := ⟨2,none,false,true,0⟩
def p_te2001w : Wiring 7 where
  slot := ![2,3,0,4,5,1,1,1,6,7,8]
  back j := match j with
    | 0 => 0
    | 1 => 1
    | 2 => 3
    | 3 => 4
    | 4 => 8
    | 5 => 9
    | 6 => 10
    | _ => 0
  limit := 7

#print axioms k_te2001w
#print axioms p_te2001w

theorem reject_te2001w (h : Marked k_te2001w x) : False := by
  exact Wiring.constant (p:=p_te2001w) (d:=k_te2001w) 7 5 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te2001w

def k_te2001b : Key := ⟨2,none,false,true,1⟩
def p_te2001b : Wiring 6 where
  slot := ![2,3,0,4,5,1,1,0,1,6,7]
  back j := match j with
    | 0 => 0
    | 1 => 1
    | 2 => 3
    | 3 => 4
    | 4 => 9
    | 5 => 10
    | _ => 0
  limit := 6

#print axioms k_te2001b
#print axioms p_te2001b

theorem reject_te2001b (h : Marked k_te2001b x) : False := by
  exact Wiring.constant (p:=p_te2001b) (d:=k_te2001b) 7 5 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te2001b

def k_te2001g : Key := ⟨2,none,false,true,2⟩
def p_te2001g : Wiring 5 where
  slot := ![2,3,0,4,5,1,1,0,0,1,6]
  back j := match j with
    | 0 => 0
    | 1 => 1
    | 2 => 3
    | 3 => 4
    | 4 => 10
    | _ => 0
  limit := 5

#print axioms k_te2001g
#print axioms p_te2001g

theorem reject_te2001g (h : Marked k_te2001g x) : False := by
  exact Wiring.constant (p:=p_te2001g) (d:=k_te2001g) 7 5 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te2001g

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection
noncomputable section
set_option maxHeartbeats 66000000
set_option maxRecDepth 68000
variable {K : Type} [Field K] [CharP K 31] {x : Fin 11→K}

def k_te2001r : Key := ⟨2,none,false,true,3⟩
def p_te2001r : Wiring 4 where
  slot := ![2,3,0,4,5,1,1,0,0,0,1]
  back j := match j with
    | 0 => 0
    | 1 => 1
    | 2 => 3
    | 3 => 4
    | _ => 0
  limit := 4

#print axioms k_te2001r
#print axioms p_te2001r

theorem reject_te2001r (h : Marked k_te2001r x) : False := by
  exact Wiring.constant (p:=p_te2001r) (d:=k_te2001r) 7 5 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te2001r

def k_te2010g : Key := ⟨2,none,true,false,2⟩
def p_te2010g : Wiring 5 where
  slot := ![2,3,0,4,1,1,5,0,0,1,6]
  back j := match j with
    | 0 => 0
    | 1 => 1
    | 2 => 3
    | 3 => 6
    | 4 => 10
    | _ => 0
  limit := 5

#print axioms k_te2010g
#print axioms p_te2010g

theorem reject_te2010g (h : Marked k_te2010g x) : False := by
  exact Wiring.constant (p:=p_te2010g) (d:=k_te2010g) 19 2 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te2010g

def k_te2010r : Key := ⟨2,none,true,false,3⟩
def p_te2010r : Wiring 4 where
  slot := ![2,3,0,4,1,1,5,0,0,0,1]
  back j := match j with
    | 0 => 0
    | 1 => 1
    | 2 => 3
    | 3 => 6
    | _ => 0
  limit := 4

#print axioms k_te2010r
#print axioms p_te2010r

theorem reject_te2010r (h : Marked k_te2010r x) : False := by
  exact Wiring.constant (p:=p_te2010r) (d:=k_te2010r) 7 4 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te2010r

def k_te2011w : Key := ⟨2,none,true,true,0⟩
def p_te2011w : Wiring 6 where
  slot := ![2,3,0,4,1,1,1,1,5,6,7]
  back j := match j with
    | 0 => 0
    | 1 => 1
    | 2 => 3
    | 3 => 8
    | 4 => 9
    | 5 => 10
    | _ => 0
  limit := 6

#print axioms k_te2011w
#print axioms p_te2011w

theorem reject_te2011w (h : Marked k_te2011w x) : False := by
  exact Wiring.constant (p:=p_te2011w) (d:=k_te2011w) 7 5 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te2011w

def k_te2011b : Key := ⟨2,none,true,true,1⟩
def p_te2011b : Wiring 5 where
  slot := ![2,3,0,4,1,1,1,0,1,5,6]
  back j := match j with
    | 0 => 0
    | 1 => 1
    | 2 => 3
    | 3 => 9
    | 4 => 10
    | _ => 0
  limit := 5

#print axioms k_te2011b
#print axioms p_te2011b

theorem reject_te2011b (h : Marked k_te2011b x) : False := by
  exact Wiring.constant (p:=p_te2011b) (d:=k_te2011b) 7 5 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te2011b

def k_te2011g : Key := ⟨2,none,true,true,2⟩
def p_te2011g : Wiring 4 where
  slot := ![2,3,0,4,1,1,1,0,0,1,5]
  back j := match j with
    | 0 => 0
    | 1 => 1
    | 2 => 3
    | 3 => 10
    | _ => 0
  limit := 4

#print axioms k_te2011g
#print axioms p_te2011g

theorem reject_te2011g (h : Marked k_te2011g x) : False := by
  exact Wiring.constant (p:=p_te2011g) (d:=k_te2011g) 19 2 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te2011g

def k_te2011r : Key := ⟨2,none,true,true,3⟩
def p_te2011r : Wiring 3 where
  slot := ![2,3,0,4,1,1,1,0,0,0,1]
  back j := match j with
    | 0 => 0
    | 1 => 1
    | 2 => 3
    | _ => 0
  limit := 3

#print axioms k_te2011r
#print axioms p_te2011r

theorem reject_te2011r (h : Marked k_te2011r x) : False := by
  exact Wiring.constant (p:=p_te2011r) (d:=k_te2011r) 7 5 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te2011r

def k_te2100r : Key := ⟨2,some 0,false,false,3⟩
def p_te2100r : Wiring 4 where
  slot := ![1,2,0,3,4,1,5,0,0,0,1]
  back j := match j with
    | 0 => 1
    | 1 => 3
    | 2 => 4
    | 3 => 6
    | _ => 0
  limit := 4

#print axioms k_te2100r
#print axioms p_te2100r

theorem reject_te2100r (h : Marked k_te2100r x) : False := by
  exact Wiring.constant (p:=p_te2100r) (d:=k_te2100r) 7 4 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te2100r

def k_te2101w : Key := ⟨2,some 0,false,true,0⟩
def p_te2101w : Wiring 6 where
  slot := ![1,2,0,3,4,1,1,1,5,6,7]
  back j := match j with
    | 0 => 1
    | 1 => 3
    | 2 => 4
    | 3 => 8
    | 4 => 9
    | 5 => 10
    | _ => 0
  limit := 6

#print axioms k_te2101w
#print axioms p_te2101w

theorem reject_te2101w (h : Marked k_te2101w x) : False := by
  exact Wiring.constant (p:=p_te2101w) (d:=k_te2101w) 7 5 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te2101w

def k_te2101b : Key := ⟨2,some 0,false,true,1⟩
def p_te2101b : Wiring 5 where
  slot := ![1,2,0,3,4,1,1,0,1,5,6]
  back j := match j with
    | 0 => 1
    | 1 => 3
    | 2 => 4
    | 3 => 9
    | 4 => 10
    | _ => 0
  limit := 5

#print axioms k_te2101b
#print axioms p_te2101b

theorem reject_te2101b (h : Marked k_te2101b x) : False := by
  exact Wiring.constant (p:=p_te2101b) (d:=k_te2101b) 7 5 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te2101b

def k_te2101g : Key := ⟨2,some 0,false,true,2⟩
def p_te2101g : Wiring 4 where
  slot := ![1,2,0,3,4,1,1,0,0,1,5]
  back j := match j with
    | 0 => 1
    | 1 => 3
    | 2 => 4
    | 3 => 10
    | _ => 0
  limit := 4

#print axioms k_te2101g
#print axioms p_te2101g

theorem reject_te2101g (h : Marked k_te2101g x) : False := by
  exact Wiring.constant (p:=p_te2101g) (d:=k_te2101g) 7 5 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te2101g

def k_te2101r : Key := ⟨2,some 0,false,true,3⟩
def p_te2101r : Wiring 3 where
  slot := ![1,2,0,3,4,1,1,0,0,0,1]
  back j := match j with
    | 0 => 1
    | 1 => 3
    | 2 => 4
    | _ => 0
  limit := 3

#print axioms k_te2101r
#print axioms p_te2101r

theorem reject_te2101r (h : Marked k_te2101r x) : False := by
  exact Wiring.constant (p:=p_te2101r) (d:=k_te2101r) 7 5 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te2101r

def k_te2110g : Key := ⟨2,some 0,true,false,2⟩
def p_te2110g : Wiring 4 where
  slot := ![1,2,0,3,1,1,4,0,0,1,5]
  back j := match j with
    | 0 => 1
    | 1 => 3
    | 2 => 6
    | 3 => 10
    | _ => 0
  limit := 4

#print axioms k_te2110g
#print axioms p_te2110g

theorem reject_te2110g (h : Marked k_te2110g x) : False := by
  exact Wiring.constant (p:=p_te2110g) (d:=k_te2110g) 19 2 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te2110g

def k_te2110r : Key := ⟨2,some 0,true,false,3⟩
def p_te2110r : Wiring 3 where
  slot := ![1,2,0,3,1,1,4,0,0,0,1]
  back j := match j with
    | 0 => 1
    | 1 => 3
    | 2 => 6
    | _ => 0
  limit := 3

#print axioms k_te2110r
#print axioms p_te2110r

theorem reject_te2110r (h : Marked k_te2110r x) : False := by
  exact Wiring.constant (p:=p_te2110r) (d:=k_te2110r) 7 4 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te2110r

def k_te2111w : Key := ⟨2,some 0,true,true,0⟩
def p_te2111w : Wiring 5 where
  slot := ![1,2,0,3,1,1,1,1,4,5,6]
  back j := match j with
    | 0 => 1
    | 1 => 3
    | 2 => 8
    | 3 => 9
    | 4 => 10
    | _ => 0
  limit := 5

#print axioms k_te2111w
#print axioms p_te2111w

theorem reject_te2111w (h : Marked k_te2111w x) : False := by
  exact Wiring.constant (p:=p_te2111w) (d:=k_te2111w) 7 5 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te2111w

def k_te2111b : Key := ⟨2,some 0,true,true,1⟩
def p_te2111b : Wiring 4 where
  slot := ![1,2,0,3,1,1,1,0,1,4,5]
  back j := match j with
    | 0 => 1
    | 1 => 3
    | 2 => 9
    | 3 => 10
    | _ => 0
  limit := 4

#print axioms k_te2111b
#print axioms p_te2111b

theorem reject_te2111b (h : Marked k_te2111b x) : False := by
  exact Wiring.constant (p:=p_te2111b) (d:=k_te2111b) 7 5 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te2111b

def k_te2111g : Key := ⟨2,some 0,true,true,2⟩
def p_te2111g : Wiring 3 where
  slot := ![1,2,0,3,1,1,1,0,0,1,4]
  back j := match j with
    | 0 => 1
    | 1 => 3
    | 2 => 10
    | _ => 0
  limit := 3

#print axioms k_te2111g
#print axioms p_te2111g

theorem reject_te2111g (h : Marked k_te2111g x) : False := by
  exact Wiring.constant (p:=p_te2111g) (d:=k_te2111g) 19 2 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te2111g

def k_te2111r : Key := ⟨2,some 0,true,true,3⟩
def p_te2111r : Wiring 2 where
  slot := ![1,2,0,3,1,1,1,0,0,0,1]
  back j := match j with
    | 0 => 1
    | 1 => 3
    | _ => 0
  limit := 2

#print axioms k_te2111r
#print axioms p_te2111r

theorem reject_te2111r (h : Marked k_te2111r x) : False := by
  exact Wiring.constant (p:=p_te2111r) (d:=k_te2111r) 7 5 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te2111r

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection
noncomputable section
set_option maxHeartbeats 66000000
set_option maxRecDepth 68000
variable {K : Type} [Field K] [CharP K 31] {x : Fin 11→K}

def k_te2300w : Key := ⟨2,some 1,false,false,0⟩
def p_te2300w : Wiring 7 where
  slot := ![2,1,0,3,4,1,5,1,6,7,8]
  back j := match j with
    | 0 => 0
    | 1 => 3
    | 2 => 4
    | 3 => 6
    | 4 => 8
    | 5 => 9
    | 6 => 10
    | _ => 0
  limit := 7

#print axioms k_te2300w
#print axioms p_te2300w

theorem reject_te2300w (h : Marked k_te2300w x) : False := by
  exact Wiring.constant (p:=p_te2300w) (d:=k_te2300w) 12 1 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te2300w

def k_te2300b : Key := ⟨2,some 1,false,false,1⟩
def p_te2300b : Wiring 6 where
  slot := ![2,1,0,3,4,1,5,0,1,6,7]
  back j := match j with
    | 0 => 0
    | 1 => 3
    | 2 => 4
    | 3 => 6
    | 4 => 9
    | 5 => 10
    | _ => 0
  limit := 6

#print axioms k_te2300b
#print axioms p_te2300b

theorem reject_te2300b (h : Marked k_te2300b x) : False := by
  exact Wiring.constant (p:=p_te2300b) (d:=k_te2300b) 12 1 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te2300b

def k_te2300g : Key := ⟨2,some 1,false,false,2⟩
def p_te2300g : Wiring 5 where
  slot := ![2,1,0,3,4,1,5,0,0,1,6]
  back j := match j with
    | 0 => 0
    | 1 => 3
    | 2 => 4
    | 3 => 6
    | 4 => 10
    | _ => 0
  limit := 5

#print axioms k_te2300g
#print axioms p_te2300g

theorem reject_te2300g (h : Marked k_te2300g x) : False := by
  exact Wiring.constant (p:=p_te2300g) (d:=k_te2300g) 12 1 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te2300g

def k_te2300r : Key := ⟨2,some 1,false,false,3⟩
def p_te2300r : Wiring 4 where
  slot := ![2,1,0,3,4,1,5,0,0,0,1]
  back j := match j with
    | 0 => 0
    | 1 => 3
    | 2 => 4
    | 3 => 6
    | _ => 0
  limit := 4

#print axioms k_te2300r
#print axioms p_te2300r

theorem reject_te2300r (h : Marked k_te2300r x) : False := by
  exact Wiring.constant (p:=p_te2300r) (d:=k_te2300r) 12 1 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te2300r

def k_te2301w : Key := ⟨2,some 1,false,true,0⟩
def p_te2301w : Wiring 6 where
  slot := ![2,1,0,3,4,1,1,1,5,6,7]
  back j := match j with
    | 0 => 0
    | 1 => 3
    | 2 => 4
    | 3 => 8
    | 4 => 9
    | 5 => 10
    | _ => 0
  limit := 6

#print axioms k_te2301w
#print axioms p_te2301w

theorem reject_te2301w (h : Marked k_te2301w x) : False := by
  exact Wiring.constant (p:=p_te2301w) (d:=k_te2301w) 12 1 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te2301w

def k_te2301b : Key := ⟨2,some 1,false,true,1⟩
def p_te2301b : Wiring 5 where
  slot := ![2,1,0,3,4,1,1,0,1,5,6]
  back j := match j with
    | 0 => 0
    | 1 => 3
    | 2 => 4
    | 3 => 9
    | 4 => 10
    | _ => 0
  limit := 5

#print axioms k_te2301b
#print axioms p_te2301b

theorem reject_te2301b (h : Marked k_te2301b x) : False := by
  exact Wiring.constant (p:=p_te2301b) (d:=k_te2301b) 12 1 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te2301b

def k_te2301g : Key := ⟨2,some 1,false,true,2⟩
def p_te2301g : Wiring 4 where
  slot := ![2,1,0,3,4,1,1,0,0,1,5]
  back j := match j with
    | 0 => 0
    | 1 => 3
    | 2 => 4
    | 3 => 10
    | _ => 0
  limit := 4

#print axioms k_te2301g
#print axioms p_te2301g

theorem reject_te2301g (h : Marked k_te2301g x) : False := by
  exact Wiring.constant (p:=p_te2301g) (d:=k_te2301g) 12 1 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te2301g

def k_te2301r : Key := ⟨2,some 1,false,true,3⟩
def p_te2301r : Wiring 3 where
  slot := ![2,1,0,3,4,1,1,0,0,0,1]
  back j := match j with
    | 0 => 0
    | 1 => 3
    | 2 => 4
    | _ => 0
  limit := 3

#print axioms k_te2301r
#print axioms p_te2301r

theorem reject_te2301r (h : Marked k_te2301r x) : False := by
  exact Wiring.constant (p:=p_te2301r) (d:=k_te2301r) 12 1 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te2301r

def k_te2310g : Key := ⟨2,some 1,true,false,2⟩
def p_te2310g : Wiring 4 where
  slot := ![2,1,0,3,1,1,4,0,0,1,5]
  back j := match j with
    | 0 => 0
    | 1 => 3
    | 2 => 6
    | 3 => 10
    | _ => 0
  limit := 4

#print axioms k_te2310g
#print axioms p_te2310g

theorem reject_te2310g (h : Marked k_te2310g x) : False := by
  exact Wiring.constant (p:=p_te2310g) (d:=k_te2310g) 19 2 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te2310g

def k_te2310r : Key := ⟨2,some 1,true,false,3⟩
def p_te2310r : Wiring 3 where
  slot := ![2,1,0,3,1,1,4,0,0,0,1]
  back j := match j with
    | 0 => 0
    | 1 => 3
    | 2 => 6
    | _ => 0
  limit := 3

#print axioms k_te2310r
#print axioms p_te2310r

theorem reject_te2310r (h : Marked k_te2310r x) : False := by
  exact Wiring.constant (p:=p_te2310r) (d:=k_te2310r) 7 4 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te2310r

def k_te2311w : Key := ⟨2,some 1,true,true,0⟩
def p_te2311w : Wiring 5 where
  slot := ![2,1,0,3,1,1,1,1,4,5,6]
  back j := match j with
    | 0 => 0
    | 1 => 3
    | 2 => 8
    | 3 => 9
    | 4 => 10
    | _ => 0
  limit := 5

#print axioms k_te2311w
#print axioms p_te2311w

theorem reject_te2311w (h : Marked k_te2311w x) : False := by
  exact Wiring.constant (p:=p_te2311w) (d:=k_te2311w) 7 5 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te2311w

def k_te2311b : Key := ⟨2,some 1,true,true,1⟩
def p_te2311b : Wiring 4 where
  slot := ![2,1,0,3,1,1,1,0,1,4,5]
  back j := match j with
    | 0 => 0
    | 1 => 3
    | 2 => 9
    | 3 => 10
    | _ => 0
  limit := 4

#print axioms k_te2311b
#print axioms p_te2311b

theorem reject_te2311b (h : Marked k_te2311b x) : False := by
  exact Wiring.constant (p:=p_te2311b) (d:=k_te2311b) 7 5 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te2311b

def k_te2311g : Key := ⟨2,some 1,true,true,2⟩
def p_te2311g : Wiring 3 where
  slot := ![2,1,0,3,1,1,1,0,0,1,4]
  back j := match j with
    | 0 => 0
    | 1 => 3
    | 2 => 10
    | _ => 0
  limit := 3

#print axioms k_te2311g
#print axioms p_te2311g

theorem reject_te2311g (h : Marked k_te2311g x) : False := by
  exact Wiring.constant (p:=p_te2311g) (d:=k_te2311g) 19 2 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te2311g

def k_te2311r : Key := ⟨2,some 1,true,true,3⟩
def p_te2311r : Wiring 2 where
  slot := ![2,1,0,3,1,1,1,0,0,0,1]
  back j := match j with
    | 0 => 0
    | 1 => 3
    | _ => 0
  limit := 2

#print axioms k_te2311r
#print axioms p_te2311r

theorem reject_te2311r (h : Marked k_te2311r x) : False := by
  exact Wiring.constant (p:=p_te2311r) (d:=k_te2311r) 7 5 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te2311r

def k_te2400r : Key := ⟨2,some 2,false,false,3⟩
def p_te2400r : Wiring 4 where
  slot := ![2,3,0,1,4,1,5,0,0,0,1]
  back j := match j with
    | 0 => 0
    | 1 => 1
    | 2 => 4
    | 3 => 6
    | _ => 0
  limit := 4

#print axioms k_te2400r
#print axioms p_te2400r

theorem reject_te2400r (h : Marked k_te2400r x) : False := by
  exact Wiring.constant (p:=p_te2400r) (d:=k_te2400r) 7 4 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te2400r

def k_te2401w : Key := ⟨2,some 2,false,true,0⟩
def p_te2401w : Wiring 6 where
  slot := ![2,3,0,1,4,1,1,1,5,6,7]
  back j := match j with
    | 0 => 0
    | 1 => 1
    | 2 => 4
    | 3 => 8
    | 4 => 9
    | 5 => 10
    | _ => 0
  limit := 6

#print axioms k_te2401w
#print axioms p_te2401w

theorem reject_te2401w (h : Marked k_te2401w x) : False := by
  exact Wiring.constant (p:=p_te2401w) (d:=k_te2401w) 7 5 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te2401w

def k_te2401b : Key := ⟨2,some 2,false,true,1⟩
def p_te2401b : Wiring 5 where
  slot := ![2,3,0,1,4,1,1,0,1,5,6]
  back j := match j with
    | 0 => 0
    | 1 => 1
    | 2 => 4
    | 3 => 9
    | 4 => 10
    | _ => 0
  limit := 5

#print axioms k_te2401b
#print axioms p_te2401b

theorem reject_te2401b (h : Marked k_te2401b x) : False := by
  exact Wiring.constant (p:=p_te2401b) (d:=k_te2401b) 7 5 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te2401b

def k_te2401g : Key := ⟨2,some 2,false,true,2⟩
def p_te2401g : Wiring 4 where
  slot := ![2,3,0,1,4,1,1,0,0,1,5]
  back j := match j with
    | 0 => 0
    | 1 => 1
    | 2 => 4
    | 3 => 10
    | _ => 0
  limit := 4

#print axioms k_te2401g
#print axioms p_te2401g

theorem reject_te2401g (h : Marked k_te2401g x) : False := by
  exact Wiring.constant (p:=p_te2401g) (d:=k_te2401g) 7 5 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te2401g

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection
noncomputable section
set_option maxHeartbeats 66000000
set_option maxRecDepth 68000
variable {K : Type} [Field K] [CharP K 31] {x : Fin 11→K}

def k_te2401r : Key := ⟨2,some 2,false,true,3⟩
def p_te2401r : Wiring 3 where
  slot := ![2,3,0,1,4,1,1,0,0,0,1]
  back j := match j with
    | 0 => 0
    | 1 => 1
    | 2 => 4
    | _ => 0
  limit := 3

#print axioms k_te2401r
#print axioms p_te2401r

theorem reject_te2401r (h : Marked k_te2401r x) : False := by
  exact Wiring.constant (p:=p_te2401r) (d:=k_te2401r) 7 5 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te2401r

def k_te2410g : Key := ⟨2,some 2,true,false,2⟩
def p_te2410g : Wiring 4 where
  slot := ![2,3,0,1,1,1,4,0,0,1,5]
  back j := match j with
    | 0 => 0
    | 1 => 1
    | 2 => 6
    | 3 => 10
    | _ => 0
  limit := 4

#print axioms k_te2410g
#print axioms p_te2410g

theorem reject_te2410g (h : Marked k_te2410g x) : False := by
  exact Wiring.constant (p:=p_te2410g) (d:=k_te2410g) 19 2 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te2410g

def k_te2410r : Key := ⟨2,some 2,true,false,3⟩
def p_te2410r : Wiring 3 where
  slot := ![2,3,0,1,1,1,4,0,0,0,1]
  back j := match j with
    | 0 => 0
    | 1 => 1
    | 2 => 6
    | _ => 0
  limit := 3

#print axioms k_te2410r
#print axioms p_te2410r

theorem reject_te2410r (h : Marked k_te2410r x) : False := by
  exact Wiring.constant (p:=p_te2410r) (d:=k_te2410r) 7 4 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te2410r

def k_te2411w : Key := ⟨2,some 2,true,true,0⟩
def p_te2411w : Wiring 5 where
  slot := ![2,3,0,1,1,1,1,1,4,5,6]
  back j := match j with
    | 0 => 0
    | 1 => 1
    | 2 => 8
    | 3 => 9
    | 4 => 10
    | _ => 0
  limit := 5

#print axioms k_te2411w
#print axioms p_te2411w

theorem reject_te2411w (h : Marked k_te2411w x) : False := by
  exact Wiring.constant (p:=p_te2411w) (d:=k_te2411w) 7 5 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te2411w

def k_te2411b : Key := ⟨2,some 2,true,true,1⟩
def p_te2411b : Wiring 4 where
  slot := ![2,3,0,1,1,1,1,0,1,4,5]
  back j := match j with
    | 0 => 0
    | 1 => 1
    | 2 => 9
    | 3 => 10
    | _ => 0
  limit := 4

#print axioms k_te2411b
#print axioms p_te2411b

theorem reject_te2411b (h : Marked k_te2411b x) : False := by
  exact Wiring.constant (p:=p_te2411b) (d:=k_te2411b) 7 5 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te2411b

def k_te2411g : Key := ⟨2,some 2,true,true,2⟩
def p_te2411g : Wiring 3 where
  slot := ![2,3,0,1,1,1,1,0,0,1,4]
  back j := match j with
    | 0 => 0
    | 1 => 1
    | 2 => 10
    | _ => 0
  limit := 3

#print axioms k_te2411g
#print axioms p_te2411g

theorem reject_te2411g (h : Marked k_te2411g x) : False := by
  exact Wiring.constant (p:=p_te2411g) (d:=k_te2411g) 19 2 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te2411g

def k_te2411r : Key := ⟨2,some 2,true,true,3⟩
def p_te2411r : Wiring 2 where
  slot := ![2,3,0,1,1,1,1,0,0,0,1]
  back j := match j with
    | 0 => 0
    | 1 => 1
    | _ => 0
  limit := 2

#print axioms k_te2411r
#print axioms p_te2411r

theorem reject_te2411r (h : Marked k_te2411r x) : False := by
  exact Wiring.constant (p:=p_te2411r) (d:=k_te2411r) 7 5 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) h
#print axioms reject_te2411r

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
