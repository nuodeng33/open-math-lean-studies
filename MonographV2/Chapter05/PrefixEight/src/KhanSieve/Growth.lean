module

public import KhanBounds.Distance

/-! A square growth potential for the entire history, including every high pivot. -/
@[expose] public section
namespace MultiplicationBudget.KhanSieve
open Polynomial BudgetAsymptotics.Circuit ReverseBounds KhanBounds
noncomputable section

variable {D : Finset ℕ} {a b z x y u v r k n e m h t : ℕ}

lemma spread (tr : Track D k e) (hx : 1 ≤ x)
    (bound : ∀ j ∈ D, j ≤ r → j ≤ x) :
    ∀ j ∈ D, j ≤ 2^(rank D r)*x := by
  induction tr with
  | start =>
    intro j hj
    have he : 1 ≤ 2^(rank {0,1} r)*x :=
      Nat.one_le_iff_ne_zero.mpr (by positivity)
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    omega
  | @step D k e a b z tr ok ih =>
    have old := ih (fun j hj => bound j (Finset.mem_insert_of_mem hj))
    intro j hj
    rw [rank_insert ok.fresh]
    rcases Finset.mem_insert.mp hj with rfl|h
    · split
      · have := old a ok.left
        have := old b ok.right
        have := ok.le
        rw [pow_succ]
        nlinarith
      next hh =>
        have hv := bound _ (Finset.mem_insert_self ..) (not_lt.mp hh)
        exact hv.trans (Nat.le_mul_of_pos_left _ (by positivity))
    exact (old _ h).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))

lemma step_square (tr : Track D k e) (ok : Choice D a b z)
    (h : x ∈ D) (hx : x ≤ y) (hz : z ≤ y) :
    4*x^2 ≤ y^2 * 2^(fee D k a b z) := by
  by_cases hh : 2 ≤ fee D k a b z
  · have ht : 4 ≤ 2^(fee D k a b z) := Nat.pow_le_pow_right (by decide : 0 < 2) hh
    rw [mul_comm]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hx _) ht
  have he := fee_lower D k a b z
  have hu := rank_le (D := D) ok.ord
  have ha {d : ℕ} (h : d ∈ D) := rank_zero (show rank D a = 0 by omega) h
  have hm := ha h
  have hi := ok.matchTop.resolve_right (fun hab => (Nat.lt_add_of_pos_right ok.pos).not_ge (ha hab))
  by_cases hf : fee D k a b z = 0
  · have := rank_zero (show rank D b = 0 by omega) h
    rw [hf,pow_zero]
    nlinarith
  have hg := spread tr (r := b) (x := b) ok.pos (fun _ _ ht => ht) _ h
  have : 2^(rank D b) ≤ 2 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : rank D b ≤ 1)
  have hxy : 3*x ≤ 2*y := by nlinarith
  rw [show fee D k a b z = 1 by omega,pow_one]
  nlinarith [Nat.pow_le_pow_left hxy 2]

end
end MultiplicationBudget.KhanSieve
