module

public import KhanBounds.Fees

@[expose] public section
namespace MultiplicationBudget.KhanBounds
open Polynomial BudgetAsymptotics.Circuit ReverseBounds
noncomputable section

/-- A nonredundant history. The last index records parameters saved
relative to normalized two-factor gates, with both orientations tested. -/
inductive Track : Finset ℕ → ℕ → ℕ → Prop where
  | start : Track {0,1} 0 0
  | step {D : Finset ℕ} {n e a b z : ℕ} (old : Track D n e) (ok : Choice D a b z) :
      Track (insert z D) (n+1) (e + fee D n a b z)

variable {K : Type} [Field K] [CharZero K] {V : Space K} {p q : K[X]}
  {D : Finset ℕ} {s : Finset K} {a b e z n m r : ℕ}

theorem Track.card (h : Track D n e) : D.card = n+2 := by
  induction h with
  | start => decide
  | step _ ok ih => rw [Finset.card_insert_of_notMem ok.fresh,ih]

theorem Track.fixed (h : Track D n e) : 0 ∈ D ∧ 1 ∈ D := by
  induction h with
  | start => decide
  | step _ _ ih => exact ⟨Finset.mem_insert_of_mem ih.1,Finset.mem_insert_of_mem ih.2⟩

theorem Track.degree (h : Track D n e) (ha : a ∈ D) : a ≤ 2^n := by
  induction h generalizing a with
  | start =>
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    omega
  | step _ ok ih =>
    rw [pow_succ]
    rcases Finset.mem_insert.mp ha with rfl|mem
    · have := ih ok.left
      have := ih ok.right
      have := ok.le
      omega
    exact (ih mem).trans (by omega)

structure Budget (n : ℕ) (V : Space K) : Prop where
  data : ∃ (D : Finset ℕ) (e : ℕ) (s : Finset K), Track D n e ∧ Pivots V D ∧
    Defined (generated s) V ∧ s.card + e + n ≤ n^2

lemma Budget.advance (h : Budget n V) (unit : (1:K[X]) ∈ V)
    (hp : p ∈ V) (hq : q ∈ V) (ord : q.natDegree ≤ p.natDegree) (fresh : p*q ∉ V) :
    Budget (n+1) (adjoin V (p*q)) := by
  obtain ⟨D,e,s,tr,piv,df,le⟩ := h.data
  obtain ⟨f,g,hf,hg,ef,eg,out,eq⟩ := normalize_pair unit hp hq fresh
  obtain ⟨v,u,hv,hz,zle,mon,eu,ez,rows,adj,pnext⟩ :=
    monic_remainder piv out tr.fixed.1
  have ok := Choice.of_pair hf hg piv (by omega) hv hz zle
  obtain ⟨t,paid,dt⟩ := pay_fee hf hg piv hv df tr.card tr.fixed.1 rfl mon eu ez rows adj
  rw [eq]
  exact ⟨_,_,_,tr.step ok,pnext,dt,by nlinarith⟩

theorem history_budget (h : History b n V) : Budget n V := by
  induction h with
  | start => exact ⟨_,_,∅,.start,pivot_inputs _,inputs_defined _,by simp⟩
  | @step n V f g old h₁ h₂ _ out ih =>
    rcases le_total g.natDegree f.natDegree with le|le
    · exact ih.advance (unit_mem old) h₁ h₂ le out
    rw [mul_comm] at out ⊢
    exact ih.advance (unit_mem old) h₂ h₁ le out

theorem Budget.upper (h : Budget n V) (hp : p ∈ V)
    (hi : AlgebraicIndependent ℚ (fun j : Fin (r+1) => p.coeff j.val)) :
    r ≤ n^2+1 := by
  obtain ⟨D,e,s,tr,piv,df,le⟩ := h.data
  have bound := readout df piv hp hi
  rw [tr.card] at bound
  omega

end
end MultiplicationBudget.KhanBounds
