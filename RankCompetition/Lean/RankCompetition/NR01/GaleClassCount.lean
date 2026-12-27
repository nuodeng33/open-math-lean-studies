module

public import RankCompetition.NR01.GaleClassEncoding

/-!
# Counting distinct spokes in the field encoding
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale

namespace Classify

open Bits

theorem sparse_fields (m d : ℕ) {i : ℕ} (hi : i < 120) :
    get 10 (choices m d) i ≤ 1 := by
  rw [choices,get_and,get_and,grid_field hi]
  exact Nat.and_le_left.trans Nat.and_le_left

theorem choice_word (m d : ℕ) :
    choices m d = vec 10 120 (get 10 (choices m d)) := by
  have h₀ : choices m d < 2^(10*120) := by
    rw [choices,grid_eq_rep]
    rw [rep_eq]
    exact Nat.and_le_left.trans_lt (Nat.and_le_left.trans_lt
      (vec_lt (w := 10) (t := 120) (f := fun _ => 1) (fun _ _ => by decide)))
  have hf (i : ℕ) (_ : i < 120) := get_lt 10 (choices m d) i
  exact get_eq h₀ (vec_lt hf) (fun i hi => (get_vec hf hi).symm) (by decide)

theorem sum_fields (n : ℕ) (f : ℕ → ℕ) :
    vec 10 n f ≡ ∑ i ∈ range n, f i [MOD 1023] := by
  induction n generalizing f with
  | zero => simp [vec,Nat.ModEq]
  | succ n ih =>
    have h : (2:ℕ)^10 ≡ 1 [MOD 1023] := by decide
    rw [step,sum_range_succ']
    have ht := (h.mul (ih (fun i => f (i+1)))).add_left (f 0)
    rw [one_mul,add_comm (f 0) (∑ i ∈ range n, f (i + 1))] at ht
    exact ht

theorem choices_card (m d : ℕ) :
    choices m d % 1023 = ∑ k ∈ range 120, get 10 (choices m d) k := by
  have h := sum_fields 120 (get 10 (choices m d))
  rw [← choice_word] at h
  apply Eq.trans h
  apply Nat.mod_eq_of_lt
  have hle := sum_le_sum (s := range 120)
    (fun i hi => sparse_fields m d (mem_range.mp hi))
  simp only [sum_const,smul_eq_mul,mul_one,card_range] at hle
  omega

theorem enough_spokes {s : Label → Bool} {t : Label → ℝ} {m d : ℕ}
    (hm : m < 256) (hd : d < 256) (hc : SameColors s m) (he : SameTies t d)
    {f : Fin 25 → Face} (h : Report s t f) : 25 ≤ choices m d % 1023 := by
  choose q hq hface hbit using fun i => marked_spoke hm hd hc he (h.eligible i)
  have hinj : Function.Injective q := by
    intro i j hij
    exact h.inj (by rw [← hface i,← hface j,hij])
  let S := univ.image q
  have hs : S ⊆ range 120 := by
    intro k hk
    obtain ⟨i,_,rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (hq _)
  have h1 (k : ℕ) (hk : k ∈ S) : get 10 (choices m d) k = 1 := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hk
    have hl := sparse_fields m d (hq i)
    have hn : get 10 (choices m d) (q i) ≠ 0 := by
      intro hz
      have h' := get_bit (show 0 < 10 by decide) (choices m d) (q i)
      rw [hz,add_zero,hbit] at h'
      exact Bool.false_ne_true h'
    exact Nat.le_antisymm hl (Nat.pos_of_ne_zero hn)
  rw [choices_card]
  calc
    25 = ∑ _k ∈ S, 1 := by
      rw [sum_const,smul_eq_mul,mul_one]
      unfold S
      rw [card_image_of_injective _ hinj,card_univ,Fintype.card_fin]
    _ = ∑ k ∈ S, get 10 (choices m d) k := (sum_congr rfl h1).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)


end Classify

end RankCompetition.NR01.Gale
