module

public import Mathlib.Combinatorics.Additive.Energy

/-! A counting bound for pairs whose sum lies in a prescribed set. -/

@[expose] public section
set_option autoImplicit false

namespace LogRank
open Finset

variable {G : Type} [AddCommGroup G] [DecidableEq G]

def differenceCount (A : Finset G) (z : G) : ℕ :=
  ((A ×ˢ A).filter (fun x => x.1 - x.2 = z)).card

private theorem energy_formula {A B D : Finset G}
    (ha : ∀ a ∈ A, ∀ b ∈ A, a - b ∈ D) :
    A.addEnergy B = ∑ z ∈ D, differenceCount A z * differenceCount B z := by
  let P := ((A ×ˢ A) ×ˢ (B ×ˢ B)).filter (fun x => x.1.1 - x.1.2 = x.2.1 - x.2.2)
  have he : A.addEnergy B = P.card := by
    unfold Finset.addEnergy P
    refine Finset.card_equiv (Equiv.prodCongr (.refl _) (Equiv.prodComm _ _)) ?_
    rintro ⟨⟨a,b⟩, c,d⟩
    simp only [mem_filter,mem_product]
    change (((a ∈ A ∧ b ∈ A) ∧ c ∈ B ∧ d ∈ B) ∧ a+c = b+d) ↔
      (((a ∈ A ∧ b ∈ A) ∧ d ∈ B ∧ c ∈ B) ∧ a-b = d-c)
    rw [sub_eq_sub_iff_add_eq_add, add_comm d b]
    exact and_congr (and_congr Iff.rfl and_comm) Iff.rfl
  have hm : Set.MapsTo (fun x : (G × G) × G × G => x.1.1 - x.1.2) (↑P : Set _) ↑D := by
    intro x hx
    have hy := (mem_product.mp (mem_product.mp (mem_filter.mp hx).1).1)
    exact ha _ hy.1 _ hy.2
  rw [he, Finset.card_eq_sum_card_fiberwise hm]
  refine Finset.sum_congr rfl fun z _ => ?_
  unfold differenceCount
  rw [← card_product, ← filter_product]
  unfold P
  rw [filter_filter]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro x _
  exact ⟨fun ⟨h,t⟩ => ⟨t,h.symm.trans t⟩, fun ⟨h,t⟩ => ⟨h.trans t.symm,h⟩⟩

theorem cross_energy_sq (A B : Finset G) :
    A.addEnergy B ^ 2 ≤ A.addEnergy A * B.addEnergy B := by
  let D := ((A ∪ B) ×ˢ (A ∪ B)).image fun x => x.1 - x.2
  have hA (a : G) (ha : a ∈ A) (b : G) (hb : b ∈ A) : a - b ∈ D :=
    mem_image.mpr ⟨(a,b),mem_product.mpr ⟨mem_union_left _ ha,mem_union_left _ hb⟩,rfl⟩
  have hB (a : G) (ha : a ∈ B) (b : G) (hb : b ∈ B) : a - b ∈ D :=
    mem_image.mpr ⟨(a,b),mem_product.mpr ⟨mem_union_right _ ha,mem_union_right _ hb⟩,rfl⟩
  rw [energy_formula hA,energy_formula hA,energy_formula hB]
  simpa only [sq] using Finset.sum_mul_sq_le_sq_mul_sq D (differenceCount A) (differenceCount B)

theorem count_sums {D : ℕ} {A B : Finset G} (hA : A.addEnergy A ≤ D)
    (hB : B.addEnergy B ≤ D) (C : Finset G) :
    ((A ×ˢ B).filter (fun xy => xy.1 + xy.2 ∈ C)).card ^ 2 ≤ C.card * D := by
  have h : A.addEnergy B ≤ D := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    exact (cross_energy_sq A B).trans (by rw [sq]; exact Nat.mul_le_mul hA hB)
  exact (card_sq_le_card_mul_addEnergy A B C).trans (Nat.mul_le_mul_left _ h)

end LogRank
