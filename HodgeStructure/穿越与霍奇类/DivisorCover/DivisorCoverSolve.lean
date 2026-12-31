import DivisorCoverLead

namespace DivisorCover
open Finset

def xValue (a b : ℕ → ℚ) (n : ℕ) : ℚ := 1 + budget a (n+1) + budget b n
def ratio (a b : ℕ → ℚ) (n : ℕ) (x : ℚ) : ℚ :=
  x * leading a (n+1) x / leading b n x

theorem simultaneous_positive {a b : ℕ → ℚ} (ha : 1 ≤ a 0) (hb : 1 ≤ b 0) (n : ℕ) :
    let x := xValue a b n
    0 < x ∧ 0 < leading a (n+1) x ∧ 0 < leading b n x := by
  have h₁ := cost_nn a (n+1)
  have h₂ := cost_nn b n
  dsimp only [xValue]
  refine ⟨by linarith,leading_pos ha ?_ ?_,leading_pos hb ?_ ?_⟩ <;> linarith

theorem cancel_two {a b : ℕ → ℚ} (ha : 1 ≤ a 0) (hb : 1 ≤ b 0) (n : ℕ) :
    let x := xValue a b n
    let B := ratio a b n x
    0 < x ∧ 0 < B ∧ revSum a (n+1) x + B * revSum b n x = 0 := by
  obtain ⟨hx,hp,hq⟩ := simultaneous_positive ha hb n
  dsimp only [ratio]
  refine ⟨hx,div_pos (mul_pos hx hp) hq,?_⟩
  rw [factor_leading _ _ hx, factor_leading _ _ hx, pow_succ]
  generalize xValue a b n = x at hq ⊢
  have he : x * leading a (n+1) x / leading b n x * leading b n x = x * leading a (n+1) x := div_mul_cancel₀ _ hq.ne'
  rw [mul_left_comm (_ / _) ((-x)^n) _, he]
  ring

def main (p h i : ℕ) : ℚ := (p.choose i : ℚ) * (h.choose i : ℚ)
def tail (p h i : ℕ) : ℚ := (p.choose (i+1) : ℚ) * (h.choose i : ℚ)

def normalize (p h : ℕ) (x B : ℚ) : ℚ :=
  ∑ i ∈ range (p+1), (p.choose i : ℚ) * (-x)^(p-i) *
       ((h.choose i : ℚ) + B * if i = 0 then 0 else (h.choose (i-1) : ℚ))

theorem split_normalize (n h : ℕ) (x B : ℚ) :
    normalize (n+1) h x B =
      revSum (main (n+1) h) (n+1) x + B * revSum (tail (n+1) h) n x := by
  unfold normalize revSum main tail
  rw [sum_range_succ',sum_range_succ' (fun i => ((n+1).choose i : ℚ) *
    (h.choose i : ℚ) * (-x)^(n+1-i))]
  simp only [ite_true, mul_zero,add_zero,Nat.choose_zero_right,Nat.cast_one, one_mul,mul_one,
    Nat.add_one_ne_zero,ite_false,Nat.sub_zero,Nat.succ_sub_succ_eq_sub]
  rw [add_right_comm (∑ i ∈ range (n+1), _),mul_sum,←sum_add_distrib]
  exact congrArg (· + (-x) ^ (n+1)) (Finset.sum_congr rfl (fun _ _ => by ring))

theorem no_background (p h : ℕ) (hp : 0 < p) :
    ∃ x B : ℚ, 0 < x ∧ 0 < B ∧ normalize p h x B = 0 := by
  cases p with
  | zero => omega
  | succ n =>
    have hm : 1 ≤ main (n+1) h 0 := by simp [main]
    have ht : 1 ≤ tail (n+1) h 0 := by
      simp only [tail,Nat.zero_add,Nat.choose_one_right,Nat.choose_zero_right,Nat.cast_one,mul_one]
      exact_mod_cast hp
    let x := xValue (main (n+1) h) (tail (n+1) h) n
    let B := ratio (main (n+1) h) (tail (n+1) h) n x
    refine ⟨x,B,?_⟩
    rw [split_normalize]
    exact cancel_two hm ht n

end DivisorCover
