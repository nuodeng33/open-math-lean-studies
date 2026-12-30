import KSFinalHlRequest

namespace KSFinal
noncomputable section
namespace Helly
open Surface CellCost Dyadic.Fermat Dyadic.Fermat.Letter

open scoped Classical

variable {a : ℕ} {ι : Type}

def height (k : Key a) := a-k.1.val
def cap (k : Key a) := (height k+1)/2
def room (k : Key a) := height k/2

def away (k : Key a) (b : Bool) : Ask a := fun t => t k≠multiplier (!b)

/-- A forced endpoint carries a separate one-request sign certificate. -/
def Pin (R : ι→Ask a) (I : Finset ι) (k : Key a) (b : Bool) :=
  Forces R I (cap k) (Single k b) ∧ Forces R I 1 (away k b)

def Safe (R : ι→Ask a) (I : Finset ι) (k : Key a) (b : Bool) :=
  Forces R I (room k) (away k b)

def Marked (R : ι→Ask a) (I : Finset ι) (i k : Key a) (b : Bool) :=
  Forces R I 1 (Link i k b)

def Allow (R : ι→Ask a) (I : Finset ι) (k : Key a) (z : ℤ) :=
  |z|≤1 ∧ (∀ b, Pin R I k b → z=multiplier b) ∧
  ∀ b, Safe R I k b → z≠multiplier (!b)

variable {R : ι→Ask a} {I : Finset ι} {k i : Key a} {b s : Bool} {x y : ℤ}

theorem cap_one (k : Key a) : 1≤cap k := by
  have := k.1.isLt
  unfold cap height
  omega

theorem cap_join (k : Key a) : cap k+room k ≤ max 2 a ∧ cap k+1≤max 2 a := by
  unfold cap room height
  omega

theorem linked (h : Up i k) :
    cap k ≤ room i ∧ 1+room k≤cap i ∧ 1≤room i := by
  have ht := h.1
  have hk := k.1.isLt
  unfold cap room height
  omega

theorem flipped (b : Bool) : multiplier (!b)= -multiplier b := by cases b <;> rfl

theorem different (b : Bool) : multiplier b≠multiplier (!b) := by
  cases b <;> decide

theorem marked_sign (h : |x|≤1) (g : |y|≤1) (e : x+y=multiplier b) :
    x≠multiplier (!b) ∧ y≠multiplier (!b) := by
  rw [abs_eq_max_neg] at h g
  cases b <;> simp [multiplier] at * <;> omega

theorem edge_sign (h : |x+y|≤1) (e : y=multiplier b) : x≠multiplier b := by
  rw [abs_eq_max_neg] at h
  cases b <;> simp [multiplier] at * <;> omega

theorem guarded {z : ℤ} (h : |z|≤1) (he : z≠multiplier (!b)) :
    z=0 ∨ z=multiplier b := by
  rw [abs_eq_max_neg] at h
  cases b <;> simp [multiplier] at * <;> omega

end Helly
end
end KSFinal
