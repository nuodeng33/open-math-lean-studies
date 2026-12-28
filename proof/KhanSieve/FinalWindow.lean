module

public import KhanSieve.Window

/-! The remainder test gives a universal window for the last full prefix and all earlier prefixes. -/
@[expose] public section
namespace MultiplicationBudget.KhanSieve
open Polynomial BudgetAsymptotics.Circuit ReverseBounds KhanBounds
noncomputable section

variable {D : Finset ℕ} {a b z x y u v r k n e m h t : ℕ}

lemma quadratic_price (hu : 3 ≤ u) (t : ℕ) : (u+t)^2 ≤ u^2*2^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ 2 t]
    nlinarith [Nat.mul_le_mul_right (u+t) (show 3 ≤ u+t by omega)]

lemma last_square (tr : Track D n e) (last : Last D n e r a b z)
    (hn : 9 ≤ n) (hr : r = n^2+n+t) (hu : u ∈ D) :
    u^2 * 2^(e+t) ≤ r^2 * 2^n := by
  obtain ⟨x,y,hx,_⟩ := tr.good (by omega) (by omega : 8 ≤ r)
  have h1 := hx.strict
  have h2 := hx.twice
  have h3 := hx.small
  have hs := spread tr (r := r) (x := x) (by omega) hx.max _ hu
  have he := Nat.pow_le_pow_left hs 2
  rw [mul_pow,← pow_mul] at he
  have upper : u^2 * 2^(e+t) ≤ x^2*2^(e+t+rank D r*2) := by
    rw [pow_add 2 (e+t)]
    refine (Nat.mul_le_mul_right (2^(e+t)) he).trans_eq ?_
    ring
  obtain ⟨p,q,s⟩ := hx.extras last.operand
  have h := last.major
  apply upper.trans
  by_cases hw : r < x+y
  · have := s hw
    exact Nat.mul_le_mul (Nat.pow_le_pow_left h3 2) (Nat.pow_le_pow_right (by decide) (by omega))
  by_cases hd : r < 2*x
  · have := q hd
    have h4 : 3*x ≤ 2*r := by omega
    have h5 : 2*x^2 ≤ r^2 := by nlinarith only [Nat.pow_le_pow_left h4 2,Nat.zero_le (x^2)]
    calc
      _ ≤ x^2 * 2^(n+1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
      _ = 2*x^2 * 2^n := by rw [pow_succ];ring
      _ ≤ _ := Nat.mul_le_mul_right _ h5
  calc
    _ ≤ x^2 * 2^(n+2) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ = (2*x)^2 * 2^n := by rw [pow_add];ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (not_lt.mp hd) 2)

theorem final_window (tr : Track D n e) (last : Last D n e r a b z)
    (hn : 9 ≤ n) (hr : n^2+n ≤ r) : ∀ u ∈ D, window n n e u := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hr
  intro u hu
  have hs := last_square tr last hn rfl hu
  have hd := quadratic_price (show 3 ≤ n^2+n by omega) t
  unfold window
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 2^t)
  calc
    _ = u^2*2^(e+t)*2^n := by simp only [pow_add];ring
    _ ≤ ((n^2+n+t)^2*2^n)*2^n := Nat.mul_le_mul_right _ hs
    _ ≤ ((n^2+n)^2*2^t*2^n)*2^n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hd)
    _ = _ := by rw [two_mul,pow_add];ring

end
end MultiplicationBudget.KhanSieve
