import Mathlib.Tactic.Ring

namespace KSBox

def Word : ℕ → Type
  | 0 => Unit
  | b+1 => Bool × Word b

def zero : (b : ℕ) → Word b
  | 0 => ()
  | b+1 => (false,zero b)

def cost : (b : ℕ) → Word b → ℕ
  | 0, _ => 0
  | b+1, (bit,g) => (if bit then 1 else 0) + cost b g

def sign : (b : ℕ) → Word b → Word b → ℤ
  | 0, _, _ => 1
  | b+1, (a,p), (s,g) => (if a && s then -1 else 1) * sign b p g

def total : (b : ℕ) → (Word b → ℤ) → ℤ
  | 0, f => f ()
  | b+1, f => total b (fun p => f (false,p)) + total b (fun p => f (true,p))

def raw (b : ℕ) (v : Word b → ℤ) (g : Word b) : ℤ :=
  total b (fun p => sign b p g * v p)

def fixed (b : ℕ) (v : Word b → ℤ) (g : Word b) : ℤ :=
  2^(cost b g) * raw b v g

def left (b : ℕ) (v : Word (b+1) → ℤ) (p : Word b) : ℤ := v (false,p)
def right (b : ℕ) (v : Word (b+1) → ℤ) (p : Word b) : ℤ := v (true,p)

theorem totalNeg (b : ℕ) (f : Word b → ℤ) :
    total b (fun p => -f p) = -total b f := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [total,total,ih (fun p => f (false,p)),ih (fun p => f (true,p))]
    ring

theorem nextPos (b : ℕ) (v : Word (b+1) → ℤ) (g : Word b) :
    fixed (b+1) v (false,g) = fixed b (left b v) g + fixed b (right b v) g := by
  simp only [fixed,raw,total,cost,sign,Bool.and_false, Bool.false_eq_true, ite_false,
    zero_add,one_mul,left,right]
  ring

theorem nextNeg (b : ℕ) (v : Word (b+1) → ℤ) (g : Word b) :
    fixed (b+1) v (true,g) = 2 * (fixed b (left b v) g - fixed b (right b v) g) := by
  simp only [fixed,raw,total,cost,sign, Bool.and_true, Bool.false_eq_true, ite_false,
    ite_true,one_mul,left,right,neg_mul,pow_add,pow_one]
  rw [totalNeg b (fun p => sign b p g * v (true,p))]
  ring

end KSBox