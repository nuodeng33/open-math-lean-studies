module

public import LogRank.AbundantPrice

/-! Hitting large sets by one short list. The family is fixed
before the choice and repetitions among the tests are harmless. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Echo

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture
variable {X Y Z E I : Type} {f : X → Y → Bool} {a b d h k m n r s t : ℕ}


variable [Fintype Y]

private def avoids (V : Finset Y) (n : ℕ) :=
  univ.filter fun z : Fin n → Y => ∀ i, z i ∉ V

private theorem avoid_card (V : Finset Y) (n : ℕ) :
    (avoids V n).card ≤ (Fintype.card Y-V.card)^n := by
  let c (z : ↥(avoids V n)) (i : Fin n) : ↥(Vᶜ) :=
    ⟨z.val i,mem_compl.mpr ((mem_filter.mp z.property).2 i)⟩
  have hi : Function.Injective c := by
    intro x y h
    exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
  simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,card_compl] using
    Fintype.card_le_of_injective c hi

private theorem small_avoid (V : Finset Y) (ht : 0 < t)
    (hv : Fintype.card Y ≤ t*V.card) (b : ℕ) :
    2^b * (avoids V (t*b)).card ≤ Fintype.card (Fin (t*b) → Y) := by
  apply (Nat.mul_le_mul_left _ (avoid_card _ _)).trans
  rw [Fintype.card_fun,Fintype.card_fin,pow_mul,pow_mul,← mul_pow]
  apply Nat.pow_le_pow_left
  apply Nat.le_of_mul_le_mul_right _ (pow_pos ht t)
  have hh : (Fintype.card Y-V.card)*t ≤ (t-1)*Fintype.card Y := by
    rw [Nat.sub_mul,Nat.sub_mul,one_mul,Nat.mul_comm (Fintype.card Y),Nat.mul_comm V.card]
    omega
  rw [mul_assoc,← mul_pow]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh _)).trans
    (by rw [mul_pow,← mul_assoc,mul_comm (_^t) (t^t)]
        exact Nat.mul_le_mul_right _ (Abundant.decay ht))

theorem hit [Nonempty Y] [Fintype I] (A : I → Finset Y) (ht : 0 < t)
    (hb : Fintype.card I < 2^b) :
    ∃ z : Fin (t*b) → Y, ∀ i, Fintype.card Y ≤ t*(A i).card → ∃ j, z j ∈ A i := by
  let S := univ.filter fun i => Fintype.card Y ≤ t*(A i).card
  let T := S.biUnion fun i => avoids (A i) (t*b)
  have hh : 2^b * T.card < 2^b * Fintype.card (Fin (t*b) → Y) := by
    apply (Nat.mul_le_mul_left _ card_biUnion_le).trans_lt
    rw [mul_sum]
    apply (sum_le_sum (fun i hi => small_avoid (A i) ht (mem_filter.mp hi).2 b)).trans_lt
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_lt_mul_of_pos_right ((card_le_univ S).trans_lt hb) Fintype.card_pos
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (Tᶜ).card by
    rw [card_compl]; exact Nat.sub_pos_of_lt (Nat.lt_of_mul_lt_mul_left hh))
  refine ⟨z,fun i hi => ?_⟩
  by_contra! hn
  exact mem_compl.mp hz (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,mem_filter.mpr ⟨mem_univ _,hn⟩⟩)

end LogRank.Echo
