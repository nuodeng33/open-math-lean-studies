import SymSixExact

namespace SymCost

inductive ThreePerm
  | one | swapAB | swapBC | swapAC | left | right
  deriving DecidableEq

namespace ThreePerm

def indices : ThreePerm → ℕ × ℕ × ℕ
  | one => (0,1,2)
  | swapAB => (1,0,2)
  | swapBC => (0,2,1)
  | swapAC => (2,1,0)
  | left => (1,2,0)
  | right => (2,0,1)

def sign : ThreePerm → ℤ
  | one | left | right => 1
  | _ => -1

def inversions (a b c : ℕ) :=
  (if a>b then 1 else 0)+(if a>c then 1 else 0)+(if b>c then 1 else 0)

theorem signs (p : ThreePerm) :
    p.sign = (-1:ℤ) ^ inversions p.indices.1 p.indices.2.1 p.indices.2.2 := by
  cases p <;> decide

theorem complete {a b c : ℕ} (hab : a≠b) (hac : a≠c) (hbc : b≠c) (hs : a+b+c=3) :
    ∃ p : ThreePerm, p.indices=(a,b,c) := by
  have h : (a=0 ∧ b=1 ∧ c=2) ∨ (a=1 ∧ b=0 ∧ c=2) ∨ (a=0 ∧ b=2 ∧ c=1) ∨
    (a=2 ∧ b=1 ∧ c=0) ∨ (a=1 ∧ b=2 ∧ c=0) ∨ (a=2 ∧ b=0 ∧ c=1) := by omega
  rcases h with h|h|h|h|h|h <;> rcases h with ⟨rfl,rfl,rfl⟩
  · exact ⟨one,rfl⟩
  · exact ⟨swapAB,rfl⟩
  · exact ⟨swapBC,rfl⟩
  · exact ⟨swapAC,rfl⟩
  · exact ⟨left,rfl⟩
  · exact ⟨right,rfl⟩

def fixed {α : Type} [DecidableEq α] (p : ThreePerm) (a b c : α) : Bool :=
  match p with
  | one => true
  | swapAB => a==b
  | swapAC => a==c
  | swapBC => b==c
  | left | right => a==b && b==c

def digit (a b c i : ℕ) : ℕ :=
  (if a=i then 1 else 0)+(if b=i then 1 else 0)+(if c=i then 1 else 0)

def accept (u v w : ℕ) (positive : Bool) : Bool :=
  if positive then u+v==w+1 else u+w==v+1

def traceTerm (p t : ThreePerm) (positive : Bool) (a b c : ℕ) : ℕ :=
   if fixed t a b c && accept (digit a b c 0) 0 p.indices.1 positive &&
      accept (digit a b c 1) 1 p.indices.2.1 positive &&
      accept (digit a b c 2) 2 p.indices.2.2 positive then 1 else 0

def tiny (f : ℕ → ℕ) := f 0+f 1+f 2

def countRows (p t : ThreePerm) (positive : Bool) : ℤ :=
  (tiny fun a => tiny fun b => tiny fun c => traceTerm p t positive a b c : ℕ)

def alternating (f : ThreePerm → ℤ) : ℤ :=
  f one-f swapAB-f swapAC-f swapBC+f left+f right

def blockTrace (t : ThreePerm) (positive : Bool) : ℤ :=
  alternating fun p => countRows p t positive

theorem blockSign (t : ThreePerm) (positive : Bool) :
    blockTrace t positive=t.sign := by
  cases t <;> cases positive <;> decide

end ThreePerm

end SymCost
