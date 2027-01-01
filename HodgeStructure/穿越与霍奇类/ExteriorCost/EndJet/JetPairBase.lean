import Mathlib.Algebra.Group.Hom.Basic

/-! The t² coefficient of U^(k+1) evaluated on a long-chain head and
a short vector. Long slots are zero-based, k=r+2. F need not be sparse. -/

namespace EndJet

structure Op (K G : Type*) [AddCommGroup K] [AddCommGroup G] where
  d : K →+ K
  b : G →+ K
  c : K →+ G
  g : G →+ G

structure State (K G : Type*) where
  long : ℕ → K
  short : G

variable {K G : Type*} [AddCommGroup K] [AddCommGroup G]

def pureSlot (k : K) (s : G) : State K G := ⟨fun i => if i=0 then k else 0,s⟩

def emptySlot : State K G := pureSlot 0 0

def combine (r : ℕ) (x : State K G) (y : State K G) : State K G :=
  ⟨fun i => (if i=0 ∨ r+1 < i then 0 else x.long (i-1)) + y.long i,
    y.short⟩

def addSlot (y z : State K G) : State K G :=
  ⟨fun i => y.long i + z.long i, y.short + z.short⟩

def linear (A : Op K G) (r : ℕ) (x : State K G) : State K G :=
  pureSlot (A.d (x.long 0) + A.b x.short) (A.c (x.long (r+1)) + A.g x.short)

def base (r : ℕ) (x : K) (y : G) : ℕ → State K G
  | 0 => pureSlot x y
  | j+1 => combine r (base r x y j) emptySlot

def first (A : Op K G) (r : ℕ) (x : K) (y : G) : ℕ → State K G
  | 0 => emptySlot
  | j+1 => combine r (first A r x y j) (linear A r (base r x y j))

def second (A : Op K G) (F : State K G → State K G) (r : ℕ)
    (x : K) (y : G) : ℕ → State K G
  | 0 => emptySlot
  | j+1 => combine r (second A F r x y j)
      (addSlot (linear A r (first A r x y j)) (F (base r x y j)))

theorem basic (r : ℕ) (x : K) (y : G) (j i : ℕ) :
    (base r x y j).long i = if i=j ∧ j ≤ r+1 then x else 0 := by
  induction j generalizing i with
  | zero => simp [base,pureSlot]
  | succ j ih =>
    simp only [base,combine,emptySlot,pureSlot,ih]
    split_ifs <;> first | omega | simp

theorem short_base (r : ℕ) (x : K) (y : G) (j : ℕ) :
    (base r x y (j+1)).short=0 := by rfl

theorem vanish (r : ℕ) (x : K) (y : G) :
    base r x y (r+2)=emptySlot := by
  have hs : (base r x y (r+2)).long = (emptySlot : State K G).long := by
    funext i
    rw [basic]
    simp [emptySlot,pureSlot]
  have hp := short_base r x y (r+1)
  cases hh : base r x y (r+2) with
  | mk l s =>
    rw [hh] at hs hp
    exact congrArg₂ State.mk hs hp

end EndJet
