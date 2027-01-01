import Std

namespace KSSpine

def vol (a : Nat) : Nat := 3 * a * (a-1) + 90

def Carrier (a : Nat) : Prop :=
  a = 5 ∨ a = 7 ∨ a = 9 ∨ a = 11 ∨ a = 13 ∨ a = 17 ∨ a = 19 ∨ a = 23

def viable (a : Nat) : List (Nat × Nat) :=
  let n := vol a
  ((List.range 41).filter (fun d =>
    decide (2 ≤ d ∧ d ≤ n/d ∧ n % d = 0 ∧ 62 ≤ d + n/d ∧ n/d < 2*a*d))).map
      (fun d => (d, n/d))

theorem cap {a : Nat} (ha : Carrier a) : vol a ≤ 1608 := by
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem first_factor {a d e : Nat} (ha : Carrier a) (hn : d*e = vol a)
    (ho : d ≤ e) : d < 41 := by
  apply Nat.lt_of_not_ge
  intro h41
  have hl : 41*41 ≤ d*e := Nat.mul_le_mul h41 (Nat.le_trans h41 ho)
  have := cap ha
  omega

theorem cutoff {a d e x y : Nat} (hd : 2 ≤ d)
    (hx : 0 < x) (hy : 0 < y)
    (hr : 2*a*d*e = x*(e*e) + y*(d*d)) : e < 2*a*d := by
  have h1 : e*e ≤ x*(e*e) := by
    simpa using Nat.mul_le_mul_right (e*e) hx
  have hd' : 0 < d := by omega
  have h2 := Nat.mul_pos hy (Nat.mul_pos hd' hd')
  apply Nat.lt_of_not_ge
  intro he
  have := Nat.mul_le_mul_right e he
  omega

theorem listed {a d e x y : Nat} (ha : Carrier a) (hd : 2 ≤ d)
    (ho : d ≤ e) (hn : d*e = vol a) (hg : 62 ≤ d + e)
    (hx : 0 < x) (hy : 0 < y) (hr : 2*a*d*e = x*(e*e) + y*(d*d)) :
    (d,e) ∈ viable a := by
  have hq : vol a / d = e := by
    rw [← hn, Nat.mul_div_cancel_left e (by omega : 0 < d)]
  have hm : vol a % d = 0 := Nat.mod_eq_zero_of_dvd ⟨e,hn.symm⟩
  have hc := cutoff hd hx hy hr
  have hf := first_factor ha hn ho
  apply List.mem_map.mpr
  refine ⟨d, ?_, ?_⟩
  · simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, hq, hm]
    exact ⟨hf,hd,ho,True.intro,hg,hc⟩
  · rw [hq]

end KSSpine