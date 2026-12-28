module

public import ReverseBounds.Loss
public import ReverseBounds.Independent

@[expose] public section

namespace MultiplicationBudget.ReverseBounds
open Polynomial
noncomputable section

open BudgetAsymptotics.Circuit

/-- Chronological pivot sets and the total number of omitted parameters.
No ordering of the successive new degrees is assumed. -/
inductive Ledger (b : ℕ) : Finset ℕ → ℕ → ℕ → Prop where
  | start : Ledger b {0,1} 0 0
  | step {D : Finset ℕ} {n c a z : ℕ} (old : Ledger b D n c) (fresh : z ∉ D)
      (top : z ≤ 2*a) (le : z ≤ b) :
      Ledger b (insert z D) (n+1) (c+cost D a z)

variable {K : Type} [Field K] [CharZero K] {s : Finset K} {D : Finset ℕ}
  {p q : K[X]} {V : Space K} {m n r b c : ℕ}

theorem Ledger.card (h : Ledger b D n c) : D.card = n+2 := by
  induction h with
  | start => decide
  | step _ fresh _ _ ih => rw [Finset.card_insert_of_notMem fresh,ih]

theorem Ledger.basic (h : Ledger b D n c) : 0 ∈ D ∧ 1 ∈ D := by
  induction h with
  | start => decide
  | step _ _ _ _ ih => exact ⟨Finset.mem_insert_of_mem ih.1,Finset.mem_insert_of_mem ih.2⟩

structure Account (b n : ℕ) (V : Space K) : Prop where
  valid : ∃ (D : Finset ℕ) (c : ℕ) (s : Finset K), Ledger b D n c ∧
    Pivots V D ∧ Defined (generated s) V ∧ s.card+c ≤ n^2+3*n

theorem account_inputs (b : ℕ) (K : Type) [Field K] [CharZero K] :
    Account b 0 (inputs K) :=
  ⟨_,_,∅,.start,pivot_inputs _,inputs_defined _,by simp⟩

theorem Account.step (h : Account b n V) (hp : p ∈ V) (hq : q ∈ V)
    (ord : q.natDegree ≤ p.natDegree) (hb : (p*q).natDegree ≤ b) (out : p*q ∉ V) :
    Account b (n+1) (adjoin V (p*q)) := by
  obtain ⟨D,c,s,L,piv,defn,pay⟩ := h.valid
  obtain ⟨z,t,hz,zle,paid,df,ph⟩ := defn.pay piv hp hq ord out
  have hd : z ≤ 2*p.natDegree := zle.trans ((natDegree_mul_le ..).trans (by omega))
  refine ⟨_,_,t,L.step hz hd (zle.trans hb),ph,df,?_⟩
  rw [L.card] at paid
  nlinarith

theorem Account.next (h : Account b n V) (hp : p ∈ V) (hq : q ∈ V)
    (hb : (p*q).natDegree ≤ b) :
    ∃ k ≤ n+1, Account b k (adjoin V (p*q)) := by
  by_cases inside : p*q ∈ V
  · have eq : adjoin V (p*q) = V := le_antisymm
      (sup_le le_rfl ((Submodule.span_singleton_le_iff_mem ..).mpr inside)) le_sup_left
    rw [eq]
    exact ⟨n,Nat.le_succ _,h⟩
  refine ⟨n+1,le_rfl,?_⟩
  rcases le_total q.natDegree p.natDegree with le|le
  · exact h.step hp hq le hb inside
  rw [mul_comm] at hb inside ⊢
  exact h.step hq hp le hb inside

theorem Account.readout_full (h : Account b n V) (hp : p ∈ V)
    (hi : AlgebraicIndependent ℚ (fun j : Fin (r+1) => p.coeff j.val)) :
    ∃ D c, Pivots V D ∧ Ledger b D n c ∧ r+c ≤ n^2+4*n+1 := by
  classical
  obtain ⟨D,c,s,L,piv,defn,pay⟩ := h.valid
  let t := s ∪ D.image p.coeff
  have dt := defn.mono (generated_mono (show s ⊆ t from Finset.subset_union_left))
  have hx : Over (generated t) p := dt.known piv hp fun j hj _ =>
    in_generated (Finset.mem_union_right _ (Finset.mem_image_of_mem p.coeff hj))
  have bound := param_bound hi fun i => hx i.val
  have tc : t.card ≤ s.card + D.card :=
    (Finset.card_union_le ..).trans (Nat.add_le_add_left Finset.card_image_le _)
  rw [L.card] at tc
  exact ⟨D,c,piv,L,by omega⟩

theorem Account.readout (h : Account b n V) (hp : p ∈ V)
    (hi : AlgebraicIndependent ℚ (fun j : Fin (r+1) => p.coeff j.val)) :
    ∃ D c, Ledger b D n c ∧ r+c ≤ n^2+4*n+1 := by
  obtain ⟨D,c,_,led,le⟩ := h.readout_full hp hi
  exact ⟨D,c,led,le⟩

theorem Account.run (run : Capped b V m p)
    (hi : AlgebraicIndependent ℚ (fun j : Fin (r+1) => p.coeff j.val))
    (h : Account b n V) :
    ∃ k ≤ n+m, ∃ D c, Ledger b D k c ∧ r+c ≤ k^2+4*k+1 := by
  induction run generalizing n with
  | finish hp => exact ⟨n,le_rfl,h.readout hp hi⟩
  | gate hf hg hc _ ih =>
    obtain ⟨k,hk,next⟩ := h.next hf hg hc
    obtain ⟨j,hj,g⟩ := ih hi next
    exact ⟨j,by omega,g⟩

theorem IndependentPoint.ledger (h : IndependentPoint b m r) :
    ∃ n ≤ m, ∃ D c, Ledger b D n c ∧ r+c ≤ n^2+4*n+1 := by
  obtain ⟨K,_,_,p,run,_,hi⟩ := h
  simpa only [Nat.zero_add] using Account.run run hi (account_inputs b K)

end
end MultiplicationBudget.ReverseBounds
