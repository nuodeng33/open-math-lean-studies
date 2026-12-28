module

public import KhanSieve.Growth

/-! A bound valid simultaneously for all target degrees above the threshold. -/
@[expose] public section
namespace MultiplicationBudget.KhanSieve
open Polynomial BudgetAsymptotics.Circuit ReverseBounds KhanBounds
noncomputable section

variable {D : Finset ℕ} {a b z x y u v r k n e m h t : ℕ}

def window (n k e x : ℕ) :=
  x^2 * 2^(n+e) ≤ (n^2+n)^2 * 2^(2*k)

lemma window.mono (h : window n k e x) (hy : y ≤ x) (ht : t ≤ e) : window n k t y :=
  le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left hy 2)
    (Nat.pow_le_pow_right (by decide : 0<2) (Nat.add_le_add_left ht n))) h

lemma window.back (tr : Track D k e) (ok : Choice D a b z)
    (h : ∀ j ∈ insert z D, window n (k+1) (e+fee D k a b z) j)
    (hx : x ∈ D) : window n k e x := by
  let y := max x z
  have hy : y ∈ insert z D := by
    rcases max_choice x z with he|he
    · rw [show y=x from he];exact Finset.mem_insert_of_mem hx
    rw [show y=z from he];exact Finset.mem_insert_self ..
  have hi := step_square tr ok hx (le_max_left x z) (le_max_right x z)
  have ht := h _ hy
  unfold window at ht ⊢
  apply le_of_mul_le_mul_left _ (by decide : 0<4)
  calc
    _ = 4*x^2*2^(n+e) := by ring
    _ ≤ y^2*2^(fee D k a b z)*2^(n+e) := Nat.mul_le_mul_right _ hi
    _ = y^2*2^(n+(e+fee D k a b z)) := by simp only [pow_add];ring
    _ ≤ _ := ht
    _ = _ := by rw [Nat.mul_add,pow_add];ring

lemma threshold_sq (k : ℕ) : 4*2^k ≤ threshold k ^2 := by
  induction k using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more k ih _ =>
    rw [threshold,pow_add]
    nlinarith

lemma square_floor (tr : Track D k e) (hk : 3 ≤ k) :
    ∃ x ∈ D, 2^(2*k+2) ≤ x^2 * 2^e := by
  have h8 : 8 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0<2) hk
  obtain ⟨x,y,hx,hp⟩ := tr.good hk h8
  have hr : rank D (2^k) = 0 := by
    apply Finset.card_eq_zero.mpr
    exact Finset.eq_empty_iff_forall_notMem.mpr fun i hi =>
      (Finset.mem_filter.mp hi).2.not_ge (tr.degree (Finset.mem_filter.mp hi).1)
  by_cases hl : 2*k+2 ≤ e
  · exact ⟨1,tr.fixed.2,by rw [one_pow,one_mul];exact Nat.pow_le_pow_right (by decide) hl⟩
  let t := 2*k+2-e
  have hu := hp t (by unfold t;omega)
  have he : 2^t ≤ x^2 := by
    have h := Nat.pow_le_pow_left hu 2
    nlinarith only [h,threshold_sq t]
  refine ⟨x,hx.top,?_⟩
  exact (Nat.pow_le_pow_right (by decide : 0<2) (show 2*k+2 ≤ t+e by unfold t;omega)).trans
    (by rw [pow_add];exact Nat.mul_le_mul_right _ he)

lemma near_powers (hn : 9 ≤ n) (hm : n ≤ 12) : (n^2+n)^2 < 2^(n+4) := by
  interval_cases n <;> decide

theorem fee_three (tr : Track D k e) (hk : 3 ≤ k) (hn : 9 ≤ n) (hm : n ≤ 12)
    (h : ∀ j ∈ D, window n (k+1) (e+t) j) : t ≤ 3 := by
  obtain ⟨x,hx,he⟩ := square_floor tr hk
  have hg : 2^(n+t) ≤ (n^2+n)^2 := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < 2^(2*k+2))
    calc
      _ ≤ 2^(n+t) * (x^2*2^e) := Nat.mul_le_mul_left _ he
      _ = x^2 * 2^(n+(e+t)) := by simp only [pow_add];ring
      _ ≤ _ := h _ hx
      _ = _ := by rw [Nat.mul_add,Nat.mul_one]
  by_contra! hi
  exact (near_powers hn hm).not_ge
    ((Nat.pow_le_pow_right (by decide : 0<2) (by omega : n+4 ≤ n+t)).trans hg)

end
end MultiplicationBudget.KhanSieve
