import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring

namespace KSSeven

variable {R : Type} [CommRing R]

def surplus : List R → R
  | [] => 0
  | x::xs => surplus xs + (1 + surplus xs) * x

theorem surplus_formula (xs : List R) :
    1 + surplus xs = (xs.map (1 + ·)).prod := by
  induction xs with
  | nil => simp [surplus]
  | cons x xs ih =>
    simp only [surplus,List.map_cons,List.prod_cons]
    rw [← ih]
    ring

theorem truncated (y z : R) (hz : z*z = 0) (m : ℕ) :
    (y+z)^(m+1) = y^(m+1) + ((m: R)+1)*y^m*z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ (y+z),ih,Nat.cast_succ]
    calc
      _ = y^(m+2) + ((m:R)+1+1)*y^(m+1)*z +
          ((m:R)+1)*y^m*(z*z) := by ring
      _ = _ := by rw [hz,mul_zero,add_zero]

theorem nil_layers (xs : List R) (h : ∀ x ∈ xs, x*x = 0) :
    (surplus xs)^(xs.length+1) = 0 ∧
    (surplus xs)^xs.length = (Nat.factorial xs.length : R)*xs.prod := by
  induction xs with
  | nil => simp [surplus]
  | cons x xs ih =>
    obtain ⟨hr,ht⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hz := h x List.mem_cons_self
    have hw : ((1+surplus xs)*x)*((1+surplus xs)*x) = 0 := by
      rw [mul_mul_mul_comm, hz, mul_zero]
    simp only [surplus,List.length_cons,List.prod_cons]
    constructor
    · rw [truncated _ _ hw,pow_succ _ (xs.length+1),hr]
      ring
    · rw [truncated _ _ hw,hr,zero_add,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
      have hw' : surplus xs ^ xs.length * (1+surplus xs) =
          (Nat.factorial xs.length : R)*xs.prod := by
        rw [mul_add,mul_one, ← pow_succ,hr,add_zero,ht]
      rw [← mul_assoc, mul_assoc ((xs.length:R)+1),hw']
      ring

end KSSeven