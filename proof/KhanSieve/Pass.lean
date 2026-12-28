module

public import KhanSieve.StepTest
public import KhanSieve.Three

/-! A certificate descends through every legitimate transition, with a lower bound on fees. -/
@[expose] public section
namespace MultiplicationBudget.KhanSieve
open Polynomial BudgetAsymptotics.Circuit ReverseBounds KhanBounds
noncomputable section

inductive Path : Finset ℕ → ℕ → ℕ → Move → Prop where
  | start : Path {0,1} 0 0 ⟨0,0,0⟩
  | step {D : Finset ℕ} {k e a b z : ℕ} {p : Move}
      (old : Path D k e p) (ok : Choice D a b z) (cap : RepeatBound D a b z) :
      Path (insert z D) (k+1) (e+fee D k a b z) ⟨a,b,z⟩

def Passed (n k : ℕ) (D : Finset ℕ) (e : ℕ) (p : Move) :=
  ∃ q, Shape D q ∧ ∃ m ≤ e, sweep n (n-k) k m q p = true

variable {D : Finset ℕ} {a b z x y u v r k n e m h t : ℕ}
variable {q : Four}

variable {p : Move}

theorem Path.track (h : Path D k e p) : Track D k e := by
  induction h with
  | start => exact .start
  | step _ ok _ ih => exact ih.step ok

lemma Passed.step (hn : 9 ≤ n) (hm : n ≤ 12) (hk : 3 ≤ k) (hu : k < n)
    (tr : Track D k e) (ok : Choice D a b z) (cap : RepeatBound D a b z)
    (h : Passed n k D e p) (he : e+fee D k a b z ≤ n+2)
    (hw : ∀ j ∈ insert z D, window n (k+1) (e+fee D k a b z) j) :
    Passed n (k+1) (insert z D) (e+fee D k a b z) ⟨a,b,z⟩ := by
  obtain ⟨q,hq,m,hl,hc⟩ := h
  have hx := hw q.x (Finset.mem_insert_of_mem hq.x)
  have hp := (window.back tr ok hw hq.x).mono le_rfl hl
  have hf := fee_three tr hk hn hm (fun j hj => hw j (Finset.mem_insert_of_mem hj))
  have hi := new_high tr hq ok hf
  have he' : m ≤ n+2 ∧ window n k m q.x := ⟨by omega,hp⟩
  rw [show n-k = (n-(k+1))+1 by omega,sweep,ite_eq_left he'] at hc
  obtain ⟨t,ht,hs⟩ := branch_pass tr hq ok cap hf (hx.mono le_rfl (Nat.add_le_add_right hl _)) hc
  refine ⟨_,hq.insert ok.fresh hi,m+max t (gapFee k q z),?_,hs⟩
  exact Nat.add_le_add hl (max_le ht (gap_le tr hq ok hi))

theorem impossible (tr : Track D n e) (last : Last D n e r a b z)
    (hn : 9 ≤ n) (hm : n ≤ 12) (hr : n^2+n ≤ r)
    (he : Closing D n e r p a b) (hc : Passed n n D e p) : False := by
  obtain ⟨q,hq,m,hk,h⟩ := hc
  have hw := (final_window tr last hn hr _ hq.x).mono le_rfl hk
  have := last.total
  have hh : m ≤ n+2 ∧ window n n m q.x := ⟨by omega,hw⟩
  rw [Nat.sub_self,sweep,ite_eq_left hh] at h
  exact final_impossible tr last hn hm hr hq he hk h

end
end MultiplicationBudget.KhanSieve
