module

public import LogRank.AbundantPrune

/-! A large subfamily cannot be covered by the rare words and the traces remaining after their removal. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Abundant

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Erasure LogRank.Positive
variable {s j a z N l : ℕ} {f : X → Y → Bool} {E : Matrix X Y ℝ}

variable [Fintype Y] {U : Finset X} {V : Finset Y}

theorem mass (hg : ∀ y, N*(group f U y).card ≤ Fintype.card Y) (V : Finset Y) :
    N*V.card ≤ (V.image (tag f U)).card*Fintype.card Y := by
  let S := V.image (tag f U)
  have he : V.card = ∑ A ∈ S, (pool f V U A).card :=
    card_eq_sum_card_fiberwise (f := tag f U) (fun _ hy => mem_image_of_mem _ hy)
  rw [he,mul_sum]
  calc
    _ ≤ ∑ _ ∈ S, Fintype.card Y := by
      apply sum_le_sum
      intro A hA
      obtain ⟨y,_,rfl⟩ := mem_image.mp hA
      exact (Nat.mul_le_mul_left _ (card_le_card (show pool f V U (tag f U y) ⊆ group f U y
        from fun _ hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩))).trans (hg y)
    _ = _ := by rw [sum_const,smul_eq_mul]

theorem thin (hg : ∀ y, N*(group f U y).card ≤ Fintype.card Y)
    (hk : k ≤ N) (h : ∀ D ⊆ U, D.card = d → ¬ Thick f V k D) :
    k*V.card ≤ 2*((small U d).card*Fintype.card Y) := by
  obtain ⟨P,hp⟩ := rare f V U d k h
  let R := marked f V U d P
  have h₁ := lost hp
  have h₂ : k*(V \ R).card ≤ (small U d).card*Fintype.card Y :=
    (Nat.mul_le_mul_right _ hk).trans ((mass hg _).trans
      (Nat.mul_le_mul_right _ (prune (fun D hm hd => (hp D hm hd).1) f V)))
  have h₃ : V.card ≤ R.card + (V \ R).card := by
    rw [add_comm]
    exact card_le_card_sdiff_add_card
  rw [two_mul]
  apply (Nat.mul_le_mul_left k h₃).trans
  rw [mul_add]
  exact add_le_add h₁ h₂

end LogRank.Abundant
