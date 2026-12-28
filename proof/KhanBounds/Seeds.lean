module

public import KhanBounds.Advance

@[expose] public section
namespace MultiplicationBudget.KhanBounds
open Polynomial BudgetAsymptotics.Circuit ReverseBounds
noncomputable section

def candidates (D : Finset ℕ) (a b : ℕ) :=
  if a+b ∈ D then Finset.range (a+b) else {a+b}

lemma Choice.candidate {D : Finset ℕ} {a b z : ℕ} (h : Choice D a b z) :
    z ∈ candidates D a b := by
  unfold candidates
  split
  next hit =>
    exact Finset.mem_range.mpr (lt_of_le_of_ne h.le fun he => h.fresh (he.symm ▸ hit))
  next hn =>
    exact Finset.mem_singleton.mpr (h.matchTop.resolve_right hn)

/-- Exhaust the first three gates, with arbitrary downward pivots retained. -/
def seeds : ℕ → ℕ → Finset ℕ → ℕ → Bool
  | 0, _, D, e => decide (∃ x ∈ D, ∃ y ∈ D, y < x ∧ x ≤ 2*y ∧
      (∀ j ∈ D, j ≤ x) ∧ threshold (8-e) ≤ 2*x)
  | i+1, n, D, e => decide (∀ a ∈ D, ∀ b ∈ D, 0 < b → b ≤ a →
      ∀ z ∈ candidates D a b, z ∉ D →
        seeds i (n+1) (insert z D) (e+fee D n a b z) = true)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem seeds_checked : seeds 3 0 {0,1} 0 = true := by decide +kernel

variable {D : Finset ℕ} {a b z x y n e r : ℕ}

theorem Track.seed (h : Track D n e) (hn : n ≤ 3) : seeds (3-n) n D e = true := by
  induction h with
  | start => exact seeds_checked
  | @step D n e a b z old ok ih =>
    have prior := ih (by omega)
    rw [show 3-n=3-(n+1)+1 by omega,seeds] at prior
    exact of_decide_eq_true prior a ok.left b ok.right ok.pos ok.ord z ok.candidate ok.fresh

theorem Track.third (h : Track D 3 e) (hr : 8 ≤ r) : Good D r 3 e := by
  have h₀ := h.seed le_rfl
  rw [show 3-3=0 from rfl,seeds] at h₀
  obtain ⟨x,hx,y,hy,lt,twice,top,le⟩ := of_decide_eq_true h₀
  have he : x ≤ r := (h.degree hx).trans hr
  have no : rank D r = 0 := by
    apply Finset.card_eq_zero.mpr
    ext j
    simp only [highRows,Finset.mem_filter,Finset.notMem_empty,iff_false]
    exact fun hj => hj.2.not_ge ((top j hj.1).trans he)
  exact ⟨x,y,⟨hx,hy,lt,twice,he,fun _ hj _ => top _ hj,Or.inl no⟩,
    fun _ hk => (threshold_mono (by omega)).trans le⟩

theorem Track.good (h : Track D n e) (hn : 3 ≤ n) (hr : 8 ≤ r) : Good D r n e := by
  induction h with
  | start => omega
  | @step D n e a b z old ok ih =>
    rcases eq_or_lt_of_le hn with he|lt
    · rw [←he]
      exact Track.third (he.symm ▸ (old.step ok)) hr
    exact (ih (by omega)).advance ok

end
end MultiplicationBudget.KhanBounds
