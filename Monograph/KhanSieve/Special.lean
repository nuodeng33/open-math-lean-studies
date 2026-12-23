module

public import KhanSieve.TopFee
public import KhanSieve.Square

/-! Count a penultimate maximum and pull both terminal factors back to the older space. -/
@[expose] public section
namespace MultiplicationBudget.KhanSieve
open Polynomial BudgetAsymptotics.Circuit ReverseBounds KhanBounds
noncomputable section

variable {D : Finset ℕ} {a b z x y u v r k n e m h t : ℕ}

variable {K : Type} [Field K] [CharZero K] {V W : Space K} {p w f g F G : K[X]}
  {s : Finset K} {v₀ : Move}

lemma Recorded.special (h : Recorded V D k e s v₀) (ok : Choice D a b z)
    (ht : rank (insert z D) z = 0) (hz : 3*k+3 ≤ z)
    (pay : r+1+t ≤ s.card + D.card + 2*(lower D a).card + 2*(lower D b).card) :
    r+(e+fee D k a b z)+rank (insert z D) a+rank (insert z D) b+(2+t) ≤
      (k+1)^2+2*(k+1)+2 := by
  have tr := h.path.track
  have ap := lt_of_lt_of_le ok.pos ok.ord
  have aa := lower_card tr.card tr.fixed.1 ok.left ap
  have bb := lower_card tr.card tr.fixed.1 ok.right ok.pos
  rw [exact_fee tr ok ht hz,rank_insert ok.fresh,rank_insert ok.fresh,
    ite_eq_left (below_new ok ht ok.left),ite_eq_left (below_new ok ht ok.right),
    show (k+1)^2 = k^2+2*k+1 by ring]
  have := tr.card
  have := h.cost
  omega

omit [CharZero K] in
lemma old_degree (piv : Pivots V D) (ok : Choice D a b z)
    (ht : rank (insert z D) z = 0) (hw : w ∈ V) : w.natDegree < z := by
  by_cases hz : w = 0
  · rw [hz,natDegree_zero]
    exact (Nat.zero_le _).trans_lt (below_new ok ht ok.left)
  exact below_new ok ht (piv.mem hw hz)

omit [CharZero K] in
lemma pull_low (piv : Pivots V D) (ok : Choice D f.natDegree g.natDegree z)
    (ht : rank (insert z D) z = 0) (hf : Clean V f) (hg : Clean V g)
    (hF : Clean (adjoin V (f*g)) F) (hd : F.natDegree < z) :
    Clean V F := by
  refine ⟨?_,hF.positive,hF.normal,hF.zero⟩
  by_contra out
  have eq := (natDegree_mul hf.normal.ne_zero hg.normal.ne_zero).trans (new_max_sum ok ht).symm
  exact hd.not_ge (eq ▸ new_pivot_le piv (by rw [eq];exact ok.fresh) hF.mem out)

lemma Recorded.budget (h : Recorded V D k e s v₀) : Budget k V :=
  ⟨_,_,_,h.path.track,h.piv,h.field,h.cost⟩

end
end MultiplicationBudget.KhanSieve
