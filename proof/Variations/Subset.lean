module

public import Variations.Degrees

@[expose] public section
namespace MultiplicationBudget.Variations
open Polynomial CutRanks
noncomputable section

open ReverseBounds

variable {K : Type} [Field K] [CharZero K] {b n i d M : ℕ} {P : Route K}

namespace Route

def paid (P : Route K) (S : Directions K) (I : Finset ℕ) := ∑ j ∈ I, (P.loss S j + 1)

lemma Valid.energy_partial (h : P.Valid b n) (S : Directions K)
    (I : Finset ℕ) (hm : ∀ j ∈ I, P.z j ≤ M) (hd : 0 < d) (hi : i ≤ n) :
    ∃ f, Histogram d M (P.old i) f ∧
      power (ReverseBounds.total (P.old i) f) + ReverseBounds.penalty d (I ∩ Finset.range i).card (area (ReverseBounds.total (P.old i) f))
        ≤ (P.paid S (I ∩ Finset.range i) : ℝ) := by
  induction i with
  | zero =>
    rw [h.init_rows]
    exact ⟨_,Histogram.blank M d,by simp [area,power,ReverseBounds.total,ReverseBounds.penalty,paid]⟩
  | succ i ih =>
    obtain ⟨f,hf,oldpay⟩ := ih (by omega)
    have fresh := h.fresh hi
    have pos := h.z_pos hi
    have top := (h.top hi).1.trans (h.top hi).2
    have charge := h.charge hi S
    have cc : (cost (P.old i) (P.a i) (P.z i):ℝ) ≤ P.loss S i := by exact_mod_cast charge
    rw [h.insert hi]
    by_cases hit : i ∈ I
    · have eq : I ∩ Finset.range (i+1) = Insert.insert i (I ∩ Finset.range i) := by
        ext j
        simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_range]
        by_cases e : j=i
        · simp [e,hit]
        simp [e,show j < i+1 ↔ j < i by omega]
      have fresh' : i ∉ I ∩ Finset.range i := by simp
      have cost_eq : P.paid S (I ∩ Finset.range (i+1)) =
          P.loss S i+1 + P.paid S (I ∩ Finset.range i) := by
        rw [eq,paid,paid,Finset.sum_insert fresh']
      rw [cost_eq,eq,Finset.card_insert_of_notMem fresh']
      push_cast
      rcases le_or_gt (P.a i+d) (P.z i) with high|low
      · obtain ⟨q,hq,added,power_le⟩ := hf.add_piece hd fresh pos high top (hm i hit)
        refine ⟨q,hq,?_⟩
        rw [added,ReverseBounds.penalty,show ((I ∩ Finset.range i).card:ℝ)+1-(1+area (ReverseBounds.total (P.old i) f))
          = (I ∩ Finset.range i).card - area (ReverseBounds.total (P.old i) f) by ring]
        unfold ReverseBounds.penalty at oldpay
        linarith only [oldpay,power_le,cc]
      obtain ⟨q,hq,et⟩ := hf.extend (g := 0) fresh pos (Or.inl rfl) (fun _ _ => rfl)
      simp only [Pi.zero_apply,zero_add] at et
      refine ⟨q,hq,?_⟩
      rw [et]
      have lim := cheap_bound (P.old i) hd low
      rw [h.card (show i ≤ n by omega)] at lim
      have count : (I ∩ Finset.range i).card ≤ i :=
        (Finset.card_le_card Finset.inter_subset_right).trans_eq (Finset.card_range i)
      have pay := ReverseBounds.penalty_step (N := (I ∩ Finset.range i).card)
        (by exact_mod_cast count) hf.mass_nonneg lim
      linarith only [pay,oldpay,cc]
    have eq : I ∩ Finset.range (i+1) = I ∩ Finset.range i := by
      ext j
      simp only [Finset.mem_inter,Finset.mem_range]
      by_cases e : j=i
      · simp [e,hit]
      simp only [show j < i+1 ↔ j < i by omega]
    obtain ⟨q,hq,et⟩ := hf.extend (g := 0) fresh pos (Or.inl rfl) (fun _ _ => rfl)
    simp only [Pi.zero_apply,zero_add] at et
    exact ⟨q,hq,by rwa [et,eq]⟩

end Route

end
end MultiplicationBudget.Variations
