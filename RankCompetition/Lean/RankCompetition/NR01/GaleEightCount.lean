module

public import RankCompetition.NR01.GaleEightMarked

/-! Counting eligible pair and triple slots in a smaller label set. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Small

open RankCompetition.NR01.Odd Odd.Gon Transfer


open Classify Bits

theorem sparse_mask (r m d : ℕ) {i : ℕ} (hi : i < 120) :
    get 10 (mask r m d) i ≤ 1 := by
  rw [mask,get_and]
  exact Nat.and_le_left.trans (sparse_fields m d hi)

theorem mask_word (r m d : ℕ) :
    mask r m d = vec 10 120 (get 10 (mask r m d)) := by
  have h₀ : mask r m d < 2^(10*120) := by
    rw [mask,choices,grid_eq_rep,rep_eq]
    exact Nat.and_le_left.trans_lt (Nat.and_le_left.trans_lt (Nat.and_le_left.trans_lt
      (vec_lt (w := 10) (t := 120) (f := fun _ => 1) (fun _ _ => by decide))))
  have hf (i : ℕ) (_ : i < 120) := get_lt 10 (mask r m d) i
  exact get_eq h₀ (vec_lt hf) (fun i hi => (get_vec hf hi).symm) (by decide)

theorem mask_card (r m d : ℕ) :
    mask r m d % 1023 = ∑ k ∈ range 120, get 10 (mask r m d) k := by
  have h := sum_fields 120 (get 10 (mask r m d))
  rw [← mask_word] at h
  apply Eq.trans h
  apply Nat.mod_eq_of_lt
  have hle := sum_le_sum (s := range 120)
    (fun i hi => sparse_mask r m d (mem_range.mp hi))
  simp only [sum_const,smul_eq_mul,mul_one,card_range] at hle
  omega

theorem enough {n r : ℕ} [NeZero n] {s : Label r → Bool} {t : Label r → ℝ} {m d : ℕ}
    (hr : r ≤ 8) (hm : m < 256) (hd : d < 256) (hc : Colors s m) (he : Ties t d)
    {f : Fin n → Face r} (h : Cycle s t f) : n ≤ mask r m d % 1023 := by
  choose q hq hface hbit using fun i => Small.marked hr hm hd hc he (h.eligible i)
  have hinj : Function.Injective q := by
    intro i j hij
    exact h.inj (by rw [← hface i,← hface j,hij])
  let S := univ.image q
  have hs : S ⊆ range 120 := by
    intro k hk
    obtain ⟨i,_,rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (hq _)
  have h1 (k : ℕ) (hk : k ∈ S) : get 10 (mask r m d) k = 1 := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hk
    have hl := sparse_mask r m d (hq i)
    have hn : get 10 (mask r m d) (q i) ≠ 0 := by
      intro hz
      have h' := get_bit (show 0 < 10 by decide) (mask r m d) (q i)
      rw [hz,add_zero,hbit] at h'
      exact Bool.false_ne_true h'
    exact Nat.le_antisymm hl (Nat.pos_of_ne_zero hn)
  rw [mask_card]
  calc
    n = ∑ _k ∈ S, 1 := by
      rw [sum_const,smul_eq_mul,mul_one]
      unfold S
      rw [card_image_of_injective _ hinj,card_univ,Fintype.card_fin]
    _ = ∑ k ∈ S, get 10 (mask r m d) k := (sum_congr rfl h1).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)



end RankCompetition.NR01.Gale.Small
