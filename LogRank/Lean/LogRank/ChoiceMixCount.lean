module

public import LogRank.ChoiceMixGate

/-! Count the two possible orientations without choosing one globally. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.ChoiceTree

open Finset
open scoped Classical
variable {X Y : Type} {M L : ℕ} {I : Finset X} {J : Finset Y}
  {a : X → ℕ} {b : Y → ℕ}

private theorem charge (hi : I.Nonempty) (F : Y → Finset X)
    (ha : ∀ x ∈ I, a x * J.card ≤ M)
    (hf : ∀ y ∈ J, (F y).card * b y ≤ L) :
    (∑ x ∈ I, ∑ y ∈ J, if x ∈ F y then a x * b y else 0) ≤ M * L := by
  obtain ⟨i,hi,hm⟩ := exists_max_image I a hi
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ J, a i * L := by
      apply sum_le_sum
      intro y hy
      rw [← sum_filter]
      have hc : (I.filter fun x => x ∈ F y).card ≤ (F y).card :=
        card_le_card fun _ h => (mem_filter.mp h).2
      calc
        _ ≤ ∑ _ ∈ I.filter (fun x => x ∈ F y), a i * b y :=
          sum_le_sum fun x hx => Nat.mul_le_mul_right _ (hm x (mem_filter.mp hx).1)
        _ = a i * ((I.filter fun x => x ∈ F y).card * b y) := by
          rw [sum_const,smul_eq_mul,mul_left_comm]
        _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hc).trans (hf y hy))
    _ = (a i * J.card) * L := by rw [sum_const,smul_eq_mul,mul_left_comm,← mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ (ha i hi)

theorem crossed (hi : I.Nonempty) (hj : J.Nonempty)
    (F : Y → Finset X) (G : X → Finset Y)
    (ha : ∀ x ∈ I, a x * J.card ≤ M) (hb : ∀ y ∈ J, b y * I.card ≤ M)
    (hf : ∀ y ∈ J, (F y).card * b y ≤ L)
    (hg : ∀ x ∈ I, (G x).card * a x ≤ L)
    (hc : ∀ x ∈ I, ∀ y ∈ J, x ∈ F y ∨ y ∈ G x) :
    (∑ x ∈ I, a x) * (∑ y ∈ J, b y) ≤ 2 * (M * L) := by
  rw [sum_mul_sum,two_mul]
  apply le_trans _ (Nat.add_le_add (charge hi F ha hf) (charge hj G hb hg))
  rw [sum_comm (s := J),← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro y hy
  rcases hc x hx y hy with h|h
  · rw [ite_eq_left h]
    exact Nat.le_add_right _ _
  rw [ite_eq_left h,mul_comm (b y)]
  exact Nat.le_add_left _ _

end LogRank.ChoiceTree
