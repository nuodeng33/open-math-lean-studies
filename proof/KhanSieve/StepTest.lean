module

public import KhanSieve.Sweep

/-! Every allowed transition is tested with no more than its proved cost. -/
@[expose] public section
namespace MultiplicationBudget.KhanSieve
open Polynomial BudgetAsymptotics.Circuit ReverseBounds KhanBounds
noncomputable section

variable {D : Finset ℕ} {a b z x y u v r k n e m h t : ℕ}
variable {q : Four}

lemma branch_pass (tr : Track D k e) (h : Shape D q) (ok : Choice D a b z)
    (cap : RepeatBound D a b z) (hf : fee D k a b z ≤ 3)
    (hw : window n (k+1) (m+fee D k a b z) q.x)
    {P : Move → ℕ → Bool} (hc : branchTest n k m q P = true) :
    ∃ t ≤ fee D k a b z, P ⟨a,b,z⟩ t = true := by
  have ho := h.order
  have hp := h.pos
  have hs := h.doubling tr
  have hl := fee_lower D k a b z
  have h₀ := h.rx
  have h₁ := h.ry
  have h₂ := h.ru
  have h₃ := h.rv
  simp only [branchTest,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨xx,xy⟩,xu⟩,xv⟩,yy⟩,yu⟩ := hc
  cases pair_cases h ok hf with
  | xx => exact ⟨0,by omega,by rw [h.high_unchanged ok (by omega) (by omega)];exact xx⟩
  | xy => exact ⟨1,by omega,by rw [h.high_unchanged ok (by omega) (by omega)];exact xy⟩
  | xu => exact ⟨2,by omega,by rw [h.high_unchanged ok (by omega) (by omega)];exact xu⟩
  | xv => exact ⟨3,by omega,by rw [h.high_unchanged ok (by omega) (by omega)];exact xv⟩
  | yy =>
    by_cases hd : q.x=2*q.y
    · rw [ite_eq_left hd,Bool.and_eq_true] at yy
      have hu := cap q h rfl rfl hd
      rcases hu.eq_or_lt with he|he
      · exact ⟨2,by omega,by rw [he];exact yy.1⟩
      obtain ⟨hb,hc⟩ := drop_floor h hf hd
      exact ⟨3,hc he,drops_true yy.2 (hw.mono le_rfl (Nat.add_le_add_left (hc he) _)) hb he⟩
    rw [ite_eq_right hd] at yy
    exact ⟨2,by omega,by rw [h.high_unchanged ok (by omega) (by omega)];exact yy⟩
  | yu =>
    by_cases hd : q.x=q.y+q.u
    · rw [ite_eq_left hd] at yu
      have ht := ok.le
      have hz : z ≠ q.x := fun he => ok.fresh (he.symm ▸ h.x)
      exact ⟨3,by omega,drops_true yu (hw.mono le_rfl (by omega)) (cross_floor h hf hd) (by omega)⟩
    rw [ite_eq_right hd] at yu
    exact ⟨3,by omega,by rw [h.high_unchanged ok (by omega) (by omega)];exact yu⟩

end
end MultiplicationBudget.KhanSieve
