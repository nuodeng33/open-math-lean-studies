module

public import KhanSieve.FinalWindow

/-! Both terminal inputs lie among the four top pivots, and the degree excess is at most two. -/
@[expose] public section
namespace MultiplicationBudget.KhanSieve
open Polynomial BudgetAsymptotics.Circuit ReverseBounds KhanBounds
noncomputable section

variable {D : Finset ℕ} {a b z x y u v r k n e m h t : ℕ}

lemma final_depth (tr : Track D n e) (hn : 9 ≤ n) (hm : n ≤ 12)
    (hr : r = n^2+n+t) : n+2 < e+t+2*rank D r+4 := by
  obtain ⟨u,hu,he⟩ := square_floor tr (by omega)
  have hp := spread tr (r := r) (x := r) (by omega) (fun _ _ h => h) _ hu
  have hl := Nat.pow_le_pow_left hp 2
  have hh := quadratic_price (show 3 ≤ n^2+n by omega) t
  rw [← hr] at hh
  have hb : 2^(2*n+2) < 2^(n+4+t+rank D r*2+e) := by
    calc
      _ ≤ u^2*2^e := he
      _ ≤ (2^(rank D r)*r)^2*2^e := Nat.mul_le_mul_right _ hl
      _ = r^2*2^(rank D r*2)*2^e := by rw [mul_pow,pow_mul];ring
      _ < 2^(n+4)*2^t*2^(rank D r*2)*2^e :=
        Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right
          (hh.trans_lt (Nat.mul_lt_mul_of_pos_right (near_powers hn hm) (by positivity)))
          (by positivity)) (by positivity)
      _ = _ := by rw [pow_add 2 _ e,pow_add 2 _ (rank D r*2),pow_add 2 _ t]
  by_contra! bad
  exact hb.not_ge (Nat.pow_le_pow_right (by decide) (by omega))

theorem low_ranks (tr : Track D n e) (last : Last D n e r a b z)
    (hn : 9 ≤ n) (hm : n ≤ 12) (hr : r = n^2+n+t) : rank D b ≤ 3 := by
  have hi := final_depth tr hn hm hr
  have hu := last.total
  have hv := fee_lower D n a b z
  have hh := rank_le (D := D) last.operand
  omega

lemma quadratic_small (hn : 9 ≤ n) (hm : n ≤ 12) : (n^2+n+3)^2 < 2^(n+5) := by
  interval_cases n <;> decide

theorem final_excess (tr : Track D n e) (last : Last D n e r a b z)
    (hn : 9 ≤ n) (hm : n ≤ 12) (hr : r = n^2+n+t) : t ≤ 2 := by
  obtain ⟨u,hu,he⟩ := square_floor tr (by omega)
  have hs := last_square tr last hn hr hu
  have h : 2^(n+2+t) ≤ r^2 := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < 2^n)
    calc
      _ = 2^(2*n+2) * 2^t := by rw [← pow_add,← pow_add,show n+2+t+n=2*n+2+t by omega]
      _ ≤ u^2*2^e*2^t := Nat.mul_le_mul_right _ he
      _ = u^2*2^(e+t) := by rw [mul_assoc,← pow_add]
      _ ≤ _ := hs
  by_contra! ht
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ t by omega)
  rw [hr,← Nat.add_assoc (n^2+n)] at h
  have hl := quadratic_price (show 3 ≤ n^2+n+3 by omega) j
  rw [← Nat.add_assoc (n+2),show n+2+3=n+5 by omega,pow_add 2 (n+5) j] at h
  exact h.not_gt (hl.trans_lt (Nat.mul_lt_mul_of_pos_right (quadratic_small hn hm) (by positivity)))

end
end MultiplicationBudget.KhanSieve
