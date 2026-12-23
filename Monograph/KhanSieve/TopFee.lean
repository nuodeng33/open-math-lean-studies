module

public import KhanSieve.Recorded

/-! Exact first fee for a large new maximum and identities for its two old ranks. -/
@[expose] public section
namespace MultiplicationBudget.KhanSieve
open Polynomial BudgetAsymptotics.Circuit ReverseBounds KhanBounds
noncomputable section

variable {D : Finset ℕ} {a b z x y u v r k n e m h t : ℕ}

variable {K : Type} [Field K] [CharZero K] {V W : Space K} {p w f g F G : K[X]}
  {s : Finset K} {v₀ : Move}

lemma below_new (ok : Choice D a b z) (ht : rank (insert z D) z = 0) (hx : x ∈ D) :
    x < z := lt_of_le_of_ne (rank_zero ht (Finset.mem_insert_of_mem hx))
      (fun he => ok.fresh (he ▸ hx))

lemma new_max_sum (ok : Choice D a b z) (ht : rank (insert z D) z = 0) :
    z = a+b := ok.matchTop.resolve_right fun h =>
  (below_new ok ht h).not_ge ok.le

lemma unforced (a b : ℕ) (D : Finset ℕ) : (forced D a b (a+b)).card = 0 := by
  apply Finset.card_eq_zero.mpr
  ext j
  simp only [forced,lower,Finset.mem_filter,Finset.notMem_empty,iff_false]
  omega

lemma many_gaps (D : Finset ℕ) (a b z : ℕ) : z ≤ (gaps D a b z).card+D.card+1 := by
  let C := cutoff D a b z
  have upper : z ≤ C+1 := by unfold C cutoff;split <;> omega
  have sub : Finset.range C ⊆ gaps D a b z ∪ D := by
    intro i hi
    by_cases hm : i ∈ D
    · exact Finset.mem_union_right _ hm
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi,hm⟩)
  have cnt := (Finset.card_le_card sub).trans (Finset.card_union_le ..)
  rw [Finset.card_range] at cnt
  omega

lemma exact_fee (tr : Track D k e) (ok : Choice D a b z) (ht : rank (insert z D) z = 0)
    (hz : 3*k+3 ≤ z) : fee D k a b z = rank D a+rank D b := by
  have cnt := many_gaps D a b z
  have := tr.card
  have hg : 2*k - (gaps D a b z).card = 0 := by omega
  unfold fee
  rw [hg,new_max_sum ok ht,unforced,add_comm a b,unforced]
  simp

lemma first_lower (tr : Track D k e) (ok : Choice D a b z)
    (hz : 3 ≤ z) : 0 < (lower D a).card := by
  have := ok.le
  have := ok.ord
  exact Finset.card_pos.mpr ⟨1,Finset.mem_filter.mpr ⟨tr.fixed.2,by omega,by omega⟩⟩

end
end MultiplicationBudget.KhanSieve
