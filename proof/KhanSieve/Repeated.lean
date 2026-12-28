module

public import KhanSieve.EndPair

/-! Apply the exact bidegree counts to the very two terminal products of the program. -/
@[expose] public section
namespace MultiplicationBudget.KhanSieve
open Polynomial BudgetAsymptotics.Circuit ReverseBounds KhanBounds
noncomputable section

variable {D : Finset ℕ} {a b z x y u v r k n e m h t : ℕ}

variable {K : Type} [Field K] [CharZero K] {V W : Space K} {p w f g F G : K[X]}
  {s : Finset K} {v₀ : Move}

set_option maxHeartbeats 600000 in
lemma EndPair.repeated (h : EndPair V D k e r z s v₀ p f g F G)
    (ht : rank (insert z D) z = 0)
    (ha : f.natDegree = F.natDegree) (hb : g.natDegree = G.natDegree)
    (kind : (z = r ∧ t = 0) ∨ (r < z ∧ F.natDegree = G.natDegree ∧ t = 2)) :
    r+(e+fee D k f.natDegree g.natDegree z)+
      rank (insert z D) F.natDegree+rank (insert z D) G.natDegree+(2+t) ≤
      (k+1)^2+2*(k+1)+2 := by
  have hz : 3*k+3 ≤ z := by
    have := h.large
    have := h.nine
    have h₁ : r ≤ z := by rcases kind with h|h <;> omega
    nlinarith
  have pos := first_lower h.old.path.track h.ok (by omega)
  have hF := pull_low h.old.piv h.ok ht h.hf h.hg h.hF
    (ha.symm.trans_lt (below_new h.ok ht h.ok.left))
  have hG := pull_low h.old.piv h.ok ht h.hf h.hg h.hG
    (hb.symm.trans_lt (below_new h.ok ht h.ok.right))
  obtain ⟨q,hq,d,id⟩ := split_mem h.hit
  obtain ⟨w,hw,c,jd⟩ := split_mem hq
  rw [jd,add_assoc] at id
  have eq := (new_max_sum h.ok ht).symm
  have sum := top_sum h.hf h.hg hF hG eq (by rw [← ha,← hb,eq])
    (old_degree h.old.piv h.ok ht hw) id
  have cw := Cost.full h.old.field h.old.piv hw
  rw [← ha,← hb]
  apply h.old.special h.ok ht hz
  rcases kind with ⟨hr,rfl⟩|⟨hr,same,rfl⟩
  · have hn : c+d ≠ 0 := by
      rw [←sum,hr,←h.hd,coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr (positive_degree (by have := h.hd;omega))
    have pair := mixed_cost (from_clean h.hf rfl) (from_clean h.hg rfl)
      (from_clean hF ha.symm) (from_clean hG hb.symm) h.old.field h.old.piv hn pos
    have := (cw.add pair).bound (r := r) (by rw [←id];exact h.hi)
    omega
  have he : c+d = 0 := sum.symm.trans (coeff_eq_zero_of_natDegree_lt (h.hd.trans_lt hr))
  have same' := hb.trans (same.symm.trans ha.symm)
  have pair := square_cost (from_clean h.hf rfl) (from_clean h.hg same')
    (from_clean hF ha.symm) (from_clean hG (same.symm.trans ha.symm))
      h.old.field h.old.piv he pos
  have := (cw.add pair).bound (r := r) (by rw [←id];exact h.hi)
  rw [same']
  omega

end
end MultiplicationBudget.KhanSieve
