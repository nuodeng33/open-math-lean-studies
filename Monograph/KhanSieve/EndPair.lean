module

public import KhanSieve.Special

/-! An overshooting penultimate maximum must cancel against a product of that degree. -/
@[expose] public section
namespace MultiplicationBudget.KhanSieve
open Polynomial BudgetAsymptotics.Circuit ReverseBounds KhanBounds
noncomputable section

variable {D : Finset ℕ} {a b z x y u v r k n e m h t : ℕ}

variable {K : Type} [Field K] [CharZero K] {V W : Space K} {p w f g F G : K[X]}
  {s : Finset K} {v₀ : Move}

structure EndPair (V : Space K) (D : Finset ℕ) (k e r z : ℕ) (s : Finset K)
    (v₀ : Move) (p f g F G : K[X]) : Prop where
  old : Recorded V D k e s v₀
  unit : (1:K[X]) ∈ V
  hf : Clean V f
  hg : Clean V g
  hF : Clean (adjoin V (f*g)) F
  hG : Clean (adjoin V (f*g)) G
  fresh : F*G ∉ adjoin V (f*g)
  ok : Choice D f.natDegree g.natDegree z
  hit : p ∈ adjoin (adjoin V (f*g)) (F*G)
  hd : p.natDegree = r
  hi : AlgebraicIndependent ℚ (fun j : Fin (r+1) => p.coeff j.val)
  large : (k+1)^2+k+1 ≤ r
  nine : 9 ≤ k+1

lemma EndPair.drops (h : EndPair V D k e r z s v₀ p f g F G)
    (last : Last (insert z D) (k+1) n r F.natDegree G.natDegree x)
    (ht : rank (insert z D) z = 0) (hr : r < z) :
    F.natDegree+G.natDegree = z := by
  have hi := last.operand
  have ord := last.ok.ord
  have bound : F.natDegree+G.natDegree ≤ z := by
    rcases last.ok.matchTop with eq | hm
    · have := last.low;omega
    exact rank_zero ht hm
  by_contra ne
  have hF := pull_low h.old.piv h.ok ht h.hf h.hg h.hF (by omega)
  have hG := pull_low h.old.piv h.ok ht h.hf h.hg h.hG (by omega)
  have prev := h.old.budget.advance h.unit hF.mem hG.mem ord
    (fun mem => h.fresh (old_mem mem))
  obtain ⟨w,hw,c,id⟩ := split_mem h.hit
  have low : w.natDegree < z := by
    have he : p-c • (F*G) = w := by rw [id,add_sub_cancel_right]
    rw [← he]
    apply lt_of_le_of_lt (natDegree_sub_le ..)
    exact max_lt (h.hd.trans_lt hr)
      ((natDegree_smul_le ..).trans_lt (natDegree_mul_le.trans_lt (by omega)))
  have hv : w ∈ V := by
    by_contra out
    have eq := (natDegree_mul h.hf.normal.ne_zero h.hg.normal.ne_zero).trans
      (new_max_sum h.ok ht).symm
    exact low.not_ge (eq ▸ new_pivot_le h.old.piv (by rw [eq];exact h.ok.fresh) hw out)
  have hp : p ∈ adjoin V (F*G) := by
    rw [id]
    exact (adjoin V (F*G)).add_mem (old_mem hv) ((adjoin V (F*G)).smul_mem _ (new_mem _ _))
  have := prev.upper hp h.hi
  have := h.large
  have := h.nine
  omega

end
end MultiplicationBudget.KhanSieve
