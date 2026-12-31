import SymCostAttain

namespace SymCost
open Finset

def level (h a k : ℕ) := a.choose k * (2*h-a).choose (h-k) * (2*(2*k-a))
def residue (h a k : ℕ) :=
  if k ≤ h then 2 * (a.choose k*k) * ((2*h-a).choose (h-k) * (h+k-a)) else 0

variable {h a k : ℕ}

theorem next_residue (hk : k ≤ h) :
  residue h a (k+1) = 2*(a.choose k*(a-k))*((2*h-a).choose (h-k)*(h-k)) := by
  rcases eq_or_lt_of_le hk with e|he
  · subst k
    simp [residue]
  have he' : h-k=h-(k+1)+1 := by omega
  rw [residue,ite_eq_left (show k+1≤h by omega),Nat.choose_succ_right_eq,
    show h+(k+1)-a = (2*h-a)-(h-(k+1)) by omega,
    ← Nat.choose_succ_right_eq (2*h-a) (h-(k+1)),← he']

theorem count_gap (ha : a ≤ h+k) (hk : k ≤ h) (hc : a ≤ 2*k) (hka : k ≤ a) :
    2*k*(h+k-a) = h*(2*(2*k-a))+2*(a-k)*(h-k) := by
  have hi : (2:ℤ)*k*((h+k-a:ℕ):ℤ) =
      h*(2*((2*k-a:ℕ):ℤ))+2*((a-k:ℕ):ℤ)*((h-k:ℕ):ℤ) := by
    rw [Nat.cast_sub ha,Nat.cast_add,Nat.cast_sub hc,Nat.cast_mul,Nat.cast_ofNat,
        Nat.cast_sub hka,Nat.cast_sub hk]
    ring
  exact_mod_cast hi

theorem residue_jump (hk : k ≤ h) (hc : a ≤ 2*k) :
    residue h a k = h*level h a k + residue h a (k+1) := by
  rw [next_residue hk,residue,ite_eq_left hk,level]
  by_cases hka : k ≤ a
  · have e := count_gap (by omega : a ≤ h+k) hk hc hka
    calc
      _ = a.choose k * (2*h-a).choose (h-k) * (2*k*(h+k-a)) := by ring
      _ = _ := by rw [e];ring
  · rw [Nat.choose_eq_zero_of_lt (by omega : a<k)]
    simp

def tail (h a k : ℕ) := residue h a (max k (a/2+1))

theorem tail_jump (hk : k ≤ h) :
    tail h a k = h*level h a k + tail h a (k+1) := by
  unfold tail
  by_cases h : a/2+1 ≤ k
  · rw [max_eq_left h,max_eq_left (by omega)]
    exact residue_jump hk (by omega)
  · rw [max_eq_right (by omega),max_eq_right (by omega),level,
      Nat.sub_eq_zero_of_le (show 2*k ≤ a by omega)]
    simp

theorem room_sum (ha : a ≤ 2*h) :
    h * room h a = residue h a (a/2+1) := by
  have hs (l : ℕ) (hl : l ≤ h+1) :
      h * ∑ k ∈ range l, level h a k + tail h a l = tail h a 0 := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [sum_range_succ,Nat.mul_add,add_assoc,← tail_jump (by omega)]
      exact ih (by omega)
  have he := hs (h+1) le_rfl
  rw [tail,tail,max_eq_left (show a/2+1 ≤ h+1 by omega),max_eq_right (Nat.zero_le _),
    residue,ite_eq_right (by omega),add_zero] at he
  exact he

end SymCost
