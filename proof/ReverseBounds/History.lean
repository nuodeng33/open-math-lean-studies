module

public import ReverseBounds.Restricted
public import ReverseBounds.Reciprocal

@[expose] public section

namespace MultiplicationBudget.ReverseBounds
open Polynomial
noncomputable section

open BudgetAsymptotics.Circuit

variable {K : Type} [Field K] {V : Space K}
  {p q : K[X]} {m n b r : ℕ}

/-- Actual nonredundant forward histories with a fixed raw product cap. -/
inductive History (b : ℕ) : ℕ → Space K → Prop where
  | start : History b 0 (inputs K)
  | step {n : ℕ} {V : Space K} {p q : K[X]} (old : History b n V)
      (left : p ∈ V) (right : q ∈ V) (bound : (p*q).natDegree ≤ b)
      (fresh : p*q ∉ V) : History b (n+1) (adjoin V (p*q))

theorem History.complete (h : History b n V) (hp : Capped b V m p) :
    Capped b (inputs K) (n+m) p := by
  induction h generalizing m with
  | start => simpa using hp
  | step old left right bound _ ih =>
    rw [Nat.succ_add]
    exact ih (.gate left right bound hp)

theorem History.compress (run : Capped b V m p) (h : History b n V) :
    ∃ k ≤ n+m, ∃ W, History b k W ∧ p ∈ W := by
  induction run generalizing n with
  | finish hp => exact ⟨n,le_rfl,_,h,hp⟩
  | @gate S i t f g left right degree _ ih =>
    by_cases fresh : f*g ∈ S
    · have eq : adjoin S (f*g) = S := le_antisymm
        (sup_le le_rfl ((Submodule.span_singleton_le_iff_mem ..).mpr fresh)) le_sup_left
      rw [eq] at ih
      obtain ⟨k,hk,rest⟩ := ih h
      exact ⟨k,by omega,rest⟩
    obtain ⟨k,hk,rest⟩ := ih (h.step left right degree fresh)
    exact ⟨k,by omega,rest⟩

variable [CharZero K]

theorem History.account (h : History b n V) : Account b n V := by
  induction h with
  | start => exact account_inputs ..
  | @step n V p q _ left right hb out ih =>
    rcases le_total q.natDegree p.natDegree with le|le
    · exact ih.step left right le hb out
    rw [mul_comm] at hb out ⊢
    exact ih.step right left le hb out

theorem History.readout (h : History b n V) (hp : p ∈ V)
    (hi : AlgebraicIndependent ℚ (fun j : Fin (r+1) => p.coeff j.val)) :
    ∃ D c, Pivots V D ∧ Ledger b D n c ∧ r+c ≤ n^2+4*n+1 :=
  h.account.readout_full hp hi

theorem IndependentPoint.history (h : IndependentPoint b m r) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (p : K[X]) (n : ℕ) (W : Space K),
      n ≤ m ∧ History b n W ∧ p ∈ W ∧ p.natDegree = r ∧
      AlgebraicIndependent ℚ (fun j : Fin (r+1) => p.coeff j.val) := by
  obtain ⟨K,_,_,p,run,hd,hi⟩ := h
  obtain ⟨k,hk,W,hw,hit⟩ := History.compress run .start
  exact ⟨K,inferInstance,inferInstance,p,k,W,by omega,hw,hit,hd,hi⟩

end
end MultiplicationBudget.ReverseBounds
