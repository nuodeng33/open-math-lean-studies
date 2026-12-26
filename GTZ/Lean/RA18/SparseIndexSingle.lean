module

public import RA18.SparseIndexResidual

/-! Every prescribed basis label must leave the selection through
some tight exchange involving just one replacement. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Index
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}
    {Q : Chart ι r} {g : ℝ} {u : Fin r → ℝ} {v : Q.J → ℝ}

private theorem single_of_only (S : Q.tests) (i : Fin r)
    (hi : (Q.lead i).val ∉ S.val) (hs : ∀ k, i ≠ k → (Q.lead k).val ∈ S.val) :
    ∃ j : Q.J, Wins Q.A Q.w (insert j.val (Q.I.erase (Q.lead i).val)) := by
  obtain ⟨hc,hq⟩ := mem_tight.mp S.property
  have hn : ¬ S.val ⊆ Q.I := by
    intro ht
    have he := eq_of_subset_of_card_le ht (Q.card.trans hc.symm).le
    exact hi (he.symm ▸ (Q.lead i).property)
  obtain ⟨j,hj,hj'⟩ := not_subset.mp hn
  have he : insert j (Q.I.erase (Q.lead i).val) ⊆ S.val := by
    refine insert_subset hj (fun a ha => ?_)
    obtain ⟨hne,hI⟩ := mem_erase.mp ha
    obtain ⟨k,hk⟩ := Q.lead.surjective ⟨a,hI⟩
    have hne' : i ≠ k := fun h => hne (by rw [h,hk])
    simpa only [hk] using hs k hne'
  have heq := eq_of_subset_of_card_le he (by
    rw [card_insert_of_notMem (fun h => hj' (mem_of_mem_erase h)),
      card_erase_of_mem (Q.lead i).property, Nat.sub_add_cancel
        (card_pos.mpr ⟨_,(Q.lead i).property⟩),hc,Q.card])
  exact ⟨⟨j,mem_compl.mpr hj'⟩,heq.symm ▸ hq⟩

theorem Normal.single (h : Normal Q g u v) (i : Fin r) :
    ∃ j : Q.J, Wins Q.A Q.w (insert j.val (Q.I.erase (Q.lead i).val)) := by
  obtain ⟨P⟩ := prices_exist h
  by_contra hn
  have hh := P.residual_pos h i
  apply hh.ne'
  refine sum_eq_zero fun S _ => ?_
  by_cases hi : (Q.lead i).val ∈ S.val
  · rw [Prices.residual,ite_eq_left hi,zero_mul]
  have hk : ¬ ∀ k, i ≠ k → (Q.lead k).val ∈ S.val :=
    fun hs => hn (single_of_only S i hi hs)
  push Not at hk
  obtain ⟨k,hne,hk⟩ := hk
  rw [P.top_vanish h S i k hne hi hk,mul_zero]

end RA18.Weight.Index
