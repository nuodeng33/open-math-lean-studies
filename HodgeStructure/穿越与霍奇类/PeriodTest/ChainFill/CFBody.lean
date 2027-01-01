import CFSeven
import Mathlib.Algebra.Group.Pi.Basic

namespace ChainFill

abbrev Body (R : Type) := (ℕ → V R) × V R

variable {R : Type} [AddCommGroup R]

def n (k : ℕ) (x : Body R) : Body R :=
  (fun i => if 0 < i ∧ i < k then x.1 (i-1) else 0, 0)

def W (x : Body R) : Body R :=
  (fun i => A (x.1 i), last (x.1 0) x.2)

def D (x : Body R) : Body R :=
  (fun i => if i = 0 then first (x.1 0) x.2 else 0, g x.2)

def H (x : Body R) : Body R := (0, h (x.1 1))

theorem n_add (k : ℕ) (x y : Body R) : n k (x+y) = n k x + n k y := by
  apply Prod.ext
  · funext i
    by_cases hi : 0 < i ∧ i < k <;> simp [n, hi]
  · simp [n]

theorem nW (k : ℕ) (x : Body R) : n k (W x) = W (n k x) := by
  apply Prod.ext
  · funext i
    by_cases hi : 0 < i ∧ i < k
    · simp [n, W, hi]
    · simp [n, W, hi, A]
      rfl
  · simp [n, W, last, v, A]
    rfl

theorem Dn (k : ℕ) (x : Body R) : D (n k x) = 0 := by
  apply Prod.ext
  · funext i
    simp [n, D, first, d, b]
  · simp [n, D, g]

theorem rel (k : ℕ) (hk : 2 ≤ k) (x : Body R) :
    n k (H x) + D (W x) = W (D x) + H (n k x) := by
  apply Prod.ext
  · funext i
    by_cases hi : i = 0
    · simp [n, W, D, H, hi, D_rel]
    · simp [n, W, D, H, hi, A]
      rfl
  · have h1 : 1 < k := hk
    simpa [n, W, D, H, h1] using G_rel (x.1 0) x.2

theorem finite_power (k : ℕ) (x : Body R) (q i : ℕ) (hq : 0 < q) :
    ((n k)^[q] x).1 i = if q ≤ i ∧ i < k then x.1 (i-q) else 0 := by
  induction q generalizing i with
  | zero => omega
  | succ q ih =>
    rw [Function.iterate_succ_apply']
    change (if 0 < i ∧ i < k then ((n k)^[q] x).1 (i-1) else 0) = _
    by_cases hq' : q = 0
    · subst q
      simp [Nat.succ_le_iff]
    · rw [ih _ (by omega)]
      rw [Nat.sub_sub, Nat.add_comm 1 q]
      split_ifs <;> first | rfl | omega

theorem n_zero (k : ℕ) (hk : 0 < k) (x : Body R) : (n k)^[k] x = 0 := by
  apply Prod.ext
  · funext i
    rw [finite_power k x k i hk, ite_eq_right (by omega)]
    rfl
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    rw [Function.iterate_succ_apply']
    rfl

theorem W_zero (x : Body R) : W^[7] x = 0 := by
  apply Prod.ext
  · funext i
    exact congrArg Prod.fst (seven (x.1 i) x.2)
  · exact congrArg (fun yz : V R × V R => yz.2) (seven (x.1 0) x.2)

end ChainFill
