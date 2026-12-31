import JetCostConsequences
import Mathlib.Data.Nat.Choose.Basic

namespace JetCost

def telescope {R : Type*} [CommRing R] (x y : R) : ℕ → R
  | 0 => 0
  | n+1 => y^n - x * telescope x y n

theorem geometric_cut {R : Type*} [CommRing R] (x y : R) (n : ℕ) :
    (x+y) * telescope x y n = y^n - (-x)^n := by
  induction n with
  | zero => simp [telescope]
  | succ n ih =>
    calc
      _ = (x+y)*y^n - x*((x+y)*telescope x y n) := by rw [telescope]; ring
      _ = _ := by rw [ih,pow_succ,pow_succ]; ring

theorem survives {R : Type*} [CommRing R] (x y : R) (n : ℕ)
    (hx : x^n = 0) :
    (x+y) * telescope x y n = y^n := by
  have e : (-x)^n = 0 := by rw [neg_pow,hx,mul_zero]
  rw [geometric_cut,e,sub_zero]

theorem compact_pair {R : Type*} [CommRing R] (x y b c : R)
    (q : ℕ) (top : x^(q+1) * b = 0) (base : y^(q+1) * c = 0) :
    (x+y) * (c * b * telescope x y (q+1)) = 0 := by
  calc
    _ = ((x+y)*telescope x y (q+1))*b*c := by ring
    _ = b * (y^(q+1) * c) - (-1:R)^(q+1)* (x^(q+1)*b)*c := by
      rw [geometric_cut,neg_pow]
      ring
    _ = 0 := by rw [top,base]; ring

def terms (i K : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => terms i K t + (K+t+i).choose i

theorem full_count (i K t : ℕ) :
    terms i K t + (K+i).choose (i+1) = (K+t+i).choose (i+1) := by
  induction t with
  | zero => simp [terms]
  | succ t ih =>
    rw [terms,add_right_comm,ih,show K+(t+1)+i = K+t+i+1 by omega,
      Nat.choose_succ_succ]
    exact Nat.add_comm _ _

theorem last_count (K t : ℕ) : terms 0 K t = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [terms,ih]

theorem binomial_bound (i K t c : ℕ) (size : c ≤ terms i K t) :
    c + (K+i).choose (i+1) ≤ (K+t+i).choose (i+1) := by
  rw [← full_count]
  exact Nat.add_le_add_right size _

theorem final_slack (K t c r s : ℕ) (bound : c ≤ terms 0 K t)
    (room : r+s+3 ≤ K) : c+1+r+s+1 ≤ K+t-1 := by
  rw [last_count] at bound
  omega

end JetCost
