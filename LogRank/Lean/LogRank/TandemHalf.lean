module

public import LogRank.TandemBase

/-! A witness in each subset gives many eligible rows for each fixed tuple. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tandem

open Finset
open scoped Classical
variable {X : Type} {A T : Finset X} {h : ℕ} {B : X → Finset X}

def Progress (A : Finset X) (B : X → Finset X) (h : ℕ) : Prop :=
  ∀ T ⊆ A, T.Nonempty → ∃ x ∈ T, T.card ≤ 2^h * (T ∩ B x).card

theorem Progress.many (hb : Progress A B h) (ht : T ⊆ A) :
    T.card ≤ 2 * (T.filter fun x => T.card ≤ 2^(h+1) * (T ∩ B x).card).card := by
  let good := T.filter fun x => T.card ≤ 2^(h+1) * (T ∩ B x).card
  have hs : good ⊆ T := filter_subset _ _
  change T.card ≤ 2 * good.card
  by_contra hlt
  have hd : T.card ≤ 2 * (T \ good).card := by
    rw [card_sdiff_of_subset hs]
    omega
  have hn : (T \ good).Nonempty := card_pos.mp (by omega)
  obtain ⟨x,hx,hx'⟩ := hb _ (sdiff_subset.trans ht) hn
  obtain ⟨hxt,hxg⟩ := mem_sdiff.mp hx
  apply hxg
  refine mem_filter.mpr ⟨hxt, hd.trans ?_⟩
  rw [pow_succ',mul_assoc]
  exact Nat.mul_le_mul_left _ (hx'.trans (Nat.mul_le_mul_left _
    (card_le_card (inter_subset_inter sdiff_subset Subset.rfl))))

theorem Progress.moment (hb : Progress A B h) (ht : T ⊆ A) (p : ℕ)
    (f : X → ℕ) (hf : ∀ x ∈ T, (T ∩ B x).card ≤ f x) :
    T.card ^ (p+1) ≤ 2^(1+(h+1)*p) * ∑ x ∈ A, (f x)^p := by
  let good := T.filter fun x => T.card ≤ 2^(h+1) * (T ∩ B x).card
  have hs : good ⊆ T := filter_subset _ _
  have hm : T.card ≤ 2 * good.card := hb.many ht
  have hu : ∑ _x ∈ good, T.card^p ≤ ∑ x ∈ good, (2^(h+1) * f x)^p := by
    apply sum_le_sum
    intro x hx
    exact Nat.pow_le_pow_left ((mem_filter.mp hx).2.trans
      (Nat.mul_le_mul_left _ (hf x (hs hx)))) _
  simp only [sum_const,smul_eq_mul,mul_pow,← mul_sum] at hu
  rw [pow_succ',pow_add,pow_mul,pow_one]
  apply (Nat.mul_le_mul_right _ hm).trans
  rw [mul_assoc,mul_assoc]
  apply Nat.mul_le_mul_left
  exact hu.trans (Nat.mul_le_mul_left _
    (sum_le_sum_of_subset_of_nonneg (hs.trans ht) (fun _ _ _ => Nat.zero_le _)))

end LogRank.Tandem
