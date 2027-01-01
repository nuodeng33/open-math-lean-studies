module

public import LogRank.PaneFlowBase

/-! Select a largest fiber of two finite indices. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.TaperFlow

open Finset Matrix Moment Real PaneFlow
open scoped Classical

variable {Y : Type} {K : ℕ} {U V : Finset Y}

theorem fiber (hv : V.Nonempty) (c : Y → Fin K × Fin K) :
    ∃ W ⊆ V, W.Nonempty ∧ log ((V.card : ℝ) / W.card) ≤ (K:ℝ)^3 ∧
      ∃ j, ∀ i ∈ W, c i = j := by
  obtain ⟨i,hi⟩ := hv
  have hk := (c i).1.isLt
  have hp : 0 < K := by omega
  let W := fun j => V.filter (fun y => c y = j)
  obtain ⟨j,_,hm⟩ := exists_max_image univ (fun j => (W j).card) ⟨c i,mem_univ _⟩
  have he : V.card = ∑ j, (W j).card := by
    have h := sum_card_fiberwise_eq_card_filter V univ c
    simpa only [W,mem_univ,filter_true] using h.symm
  have hc := he.trans_le (sum_le_sum (s := univ) fun a ha => hm a ha)
  rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,smul_eq_mul] at hc
  have hn : (W j).Nonempty := by
    by_contra! h
    rw [h,card_empty,mul_zero] at hc
    exact (Nat.not_lt_of_le hc) (card_pos.mpr ⟨i,hi⟩)
  refine ⟨W j,filter_subset _ _,hn,?_,j,fun i h => (mem_filter.mp h).2⟩
  have ha : (V.card:ℝ) / (W j).card ≤ (K:ℝ)^2 := by
    rw [div_le_iff₀ (card_real hn),sq]
    exact_mod_cast hc
  have ht : 1 ≤ (K:ℝ) := by exact_mod_cast hp
  have hr := log_le_sub_one_of_pos (div_pos (card_real (show V.Nonempty from ⟨i,hi⟩))
    (card_real hn))
  exact (hr.trans (sub_le_self _ zero_le_one)).trans
    (ha.trans (pow_le_pow_right₀ ht (by decide)))

end LogRank.TaperFlow
