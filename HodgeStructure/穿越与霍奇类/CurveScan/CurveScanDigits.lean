import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A uniform separating family of exponents for the period expansion.
Only the selected index is required to be made of base-p digits. -/
namespace CurveScan
def num (p : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + p * num p xs

def degree (p : ℕ) (xs : List ℕ) :=
  p ^ xs.length * xs.sum + num p xs

def valid (p : ℕ) (xs : List ℕ) := ∀ x ∈ xs, x < p

variable {p : ℕ}

theorem lower_tail {x : ℕ} {xs : List ℕ} (h : valid p (x :: xs)) :
    x < p ∧ valid p xs :=
  ⟨h x (by simp), fun i hi => h i (by simp [hi])⟩

theorem num_lt {xs : List ℕ} (h : valid p xs) :
    num p xs < p ^ xs.length := by
  induction xs with
  | nil => simp [num]
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := lower_tail h
    have ha := Nat.mul_le_mul_left p (show num p xs + 1 ≤ p ^ xs.length from ih ht)
    rw [mul_add, mul_one] at ha
    rw [num, List.length_cons, pow_succ', add_comm]
    omega

theorem sum_le {xs : List ℕ} (h : valid p xs) :
    xs.sum ≤ (p-1)*xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := lower_tail h
    have h' := ih ht
    rw [List.sum_cons, List.length_cons, Nat.mul_succ]
    omega

theorem degree_le {xs : List ℕ} (h : valid p xs) :
    degree p xs < ((p-1)*xs.length+1)*p^xs.length := by
  have ht := Nat.mul_le_mul_left (p^xs.length) (sum_le h)
  have hn := num_lt h
  rw [degree, mul_comm ((p-1)*xs.length+1), Nat.mul_succ]
  omega

theorem carry (hp : 1 < p) {xs ys : List ℕ} (hl : ys.length = xs.length)
    (h : valid p xs) {e k : ℕ}
    (hn : e + num p ys = num p xs + p ^ xs.length * k) :
    xs.sum ≤ e + ys.sum ∧ (e + ys.sum ≤ xs.sum → e = 0 → ys = xs) := by
  induction xs generalizing e ys with
  | nil =>
    cases ys with
    | nil => simp
    | cons => simp at hl
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := lower_tail h
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      rw [List.length_cons, List.length_cons, Nat.succ_inj] at hl
      rw [List.sum_cons, List.sum_cons]
      rw [num, num, List.length_cons, pow_succ', mul_assoc] at hn
      have hh : num p ys ≤ num p xs + p ^ xs.length * k := by
        by_contra! hbig
        have hh' := Nat.mul_le_mul_left p hbig
        simp only [Nat.succ_eq_add_one, mul_add, mul_one] at hh'
        omega
      obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le hh
      have hs' : e + y = x + p * c := by
        rw [add_assoc x, ← mul_add, hc, mul_add] at hn
        omega
      have he : c + num p ys = num p xs + p ^ xs.length * k := (add_comm _ _).trans hc.symm
      obtain ⟨h1,h2⟩ := ih hl ht he
      have hle : c ≤ p*c := by simpa using Nat.mul_le_mul_right c (show 1 ≤ p by omega)
      refine ⟨by omega,?_⟩
      intro hs e0
      have hc0 : c = 0 := by
        by_contra hcne
        have hlt : c < p*c := by simpa using Nat.mul_lt_mul_of_pos_right hp (Nat.pos_of_ne_zero hcne)
        omega
      have hy : y=x := by rw [hc0, mul_zero] at hs'; omega
      rw [hy,h2 (by omega) hc0]

theorem inject (hp : 1 < p) {xs ys : List ℕ} (hl : ys.length = xs.length)
    (h : valid p xs) (hd : degree p ys = degree p xs) : ys = xs := by
  have hn := num_lt h
  rw [degree, degree, hl] at hd
  have hs : ys.sum ≤ xs.sum := by
    by_contra! hbig
    have h1 := Nat.mul_le_mul_left (p^xs.length) hbig
    rw [Nat.mul_succ] at h1
    omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hs
  have e : 0 + num p ys = num p xs + p ^ xs.length * k := by
    rw [hk, mul_add] at hd
    omega
  exact (carry hp hl h e).2 (by simpa using hs) rfl

end CurveScan
