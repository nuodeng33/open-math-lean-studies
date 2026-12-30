module

public import LogRank.ChoiceMixWords

/-! A monochromatic lookup rectangle fixes one bit per retained column. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.ChoiceTree

open Finset FourTree ParityGrid
open scoped Classical
variable {q e : ℕ} {X : Type}

theorem lookup_cap (q : ℕ) :
    Cap (fun (x : Fin q → Bool) i => x i) (Fintype.card (Fin q → Bool)) := by
  intro S T t ht
  let overwrite (x : ↥S × (↥T → Bool)) (j : Fin q) :=
    if h : j ∈ T then x.2 ⟨j,h⟩ else x.1.val j
  have hi : Function.Injective overwrite := by
    intro x y he
    apply Prod.ext
    · apply Subtype.ext
      funext j
      by_cases h : j ∈ T
      · exact (ht _ x.1.property j h).trans (ht _ y.1.property j h).symm
      simpa [overwrite,h] using congrFun he j
    funext j
    simpa [overwrite,j.property] using congrFun he j.val
  have hc := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,
    Fintype.card_coe] at hc
  exact (Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n := T.card)).le).trans hc

private theorem head_inj : Function.Injective (fun v : Leaf 0 → X => v Fin.elim0) := by
  intro u v h
  funext i
  rw [Subsingleton.elim i (Fin.elim0 : Leaf 0)]
  exact h

private theorem head_card [Fintype X] :
    Fintype.card (Leaf 0 → X) = Fintype.card X := by
  simp [Leaf]

theorem base (hq : 2^e ≤ q) : Rate (address 0 q) e := by
  refine ⟨Fintype.card (Fin q → Bool), (lookup_cap q).pull head_inj head_inj,?_⟩
  rw [Nat.mul_comm]
  apply Nat.mul_le_mul
  · exact (head_card (X := Fin q → Bool)).symm.le
  exact hq.trans_eq ((Fintype.card_fin q).symm.trans (head_card (X := Fin q)).symm)

end LogRank.ChoiceTree
