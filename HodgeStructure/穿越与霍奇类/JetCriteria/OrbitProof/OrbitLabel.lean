namespace OrbitLabel

inductive Pair where
  | ab | ac | ad | bc | bd | cd
  deriving DecidableEq

inductive Spot where
  | a | b | c | d
  deriving DecidableEq

inductive Slot where
  | first | second | third
  deriving DecidableEq

open Pair Spot Slot

def pick (q : Bool) : Spot → Slot → Bool
  | a => fun p => match p with | first => false | second => false | third => q
  | b => fun p => match p with | first => false | second => true | third => !q
  | c => fun p => match p with | first => true | second => false | third => !q
  | d => fun p => match p with | first => true | second => true | third => q

def label (q : Bool) : Pair → Slot × Bool
  | ab => (first,false)
  | ac => (second,false)
  | ad => (third,q)
  | bc => (third,!q)
  | bd => (second,true)
  | cd => (first,true)

def opposite : Pair → Pair
  | ab => cd | ac => bd | ad => bc | bc => ad | bd => ac | cd => ab

def contains : Pair → Spot → Bool
  | ab, a | ab,b | ac,a | ac,c | ad,a | ad,d
  | bc, b | bc,c | bd,b | bd,d | cd,c | cd,d => true
  | _,_ => false

theorem sums (q : Bool) (p : Spot) :
    (pick q p first ^^ pick q p second ^^ pick q p third) = q := by
  cases p <;> cases q <;> decide

theorem allPicks (q a' b' c' : Bool)
    (h : (a' ^^ b' ^^ c')=q) :
    ∃ p, pick q p first=a' ∧ pick q p second=b' ∧ pick q p third=c' := by
  subst q
  cases a' <;> cases b'
  · exact ⟨a,rfl,rfl,by cases c' <;> rfl⟩
  · exact ⟨b,rfl,rfl,by cases c' <;> rfl⟩
  · exact ⟨c,rfl,rfl,by cases c' <;> rfl⟩
  · exact ⟨d,rfl,rfl,by cases c' <;> rfl⟩

theorem distinct (q : Bool) (i j : Pair) (h : label q i=label q j) : i=j := by
  cases q <;> cases i <;> cases j <;> revert h <;> decide

theorem members (q : Bool) (i : Pair) (p : Spot) :
    (pick q p (label q i).1=(label q i).2) ↔ contains i p=true := by
  cases q <;> cases i <;> cases p <;> decide

theorem flip (q : Bool) (i : Pair) :
    label q (opposite i) = ((label q i).1, !(label q i).2) := by
  cases q <;> cases i <;> decide

end OrbitLabel