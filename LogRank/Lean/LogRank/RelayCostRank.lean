module

public import LogRank.RelayCostTable
public import LogRank.TwinMinorCost

/-! A real factorization of the address predicates with one extra coordinate per copy. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.RelayCost

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y : Type} {s d : ℕ}

private theorem indicators [Fintype Y] (f : X → Y → Bool) :
    ∃ (I : Type) (_ : Fintype I) (a : X → I → ℝ) (b : Bool → Y → I → ℝ),
      Fintype.card I = (commMatrix f).rank + 1 ∧
      ∀ x y t, (∑ j, a x j * b t y j) = if f x y = t then 1 else 0 := by
  obtain ⟨c,B,_,he⟩ := TwinMinor.basis_model f
  let I := Option (Fin (bitMatrix f).rank)
  let a (x : X) : I → ℝ := fun
    | none => 1
    | some j => if f x (c j) then 1 else 0
  let b (t : Bool) (y : Y) : I → ℝ := fun
    | none => if t then 0 else 1
    | some j => if t then B y j else -B y j
  refine ⟨I,inferInstance,a,b,by simp [I,matrix_eq],?_⟩
  intro x y t
  have h : (∑ j, a x (some j) * B y j) = bitMatrix f x y := by
    rw [he]
    exact sum_congr rfl fun j _ => mul_comm _ _
  rw [Fintype.sum_option]
  cases t <;> cases hf : f x y <;>
    simp only [b,Bool.false_eq_true,ite_false,ite_true,mul_neg,sum_neg_distrib,h] <;>
    simp [a,bitMatrix,hf]

private theorem address {I : Type} [Fintype I] {f : X → Y → Bool}
    {a : X → I → ℝ} {b : Bool → Y → I → ℝ}
    (he : ∀ x y t, (∑ j, a x j * b t y j) = if f x y = t then 1 else 0)
    (x : Fin s → X) (y : Fin s → Y) (t : Fin s → Bool) :
    (∑ w : Fin s → I, (∏ i, a (x i) (w i)) * (∏ i, b (t i) (y i) (w i))) =
      if (fun i => f (x i) (y i)) = t then 1 else 0 := by
  simp only [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i : Fin s => fun j => a (x i) j * b (t i) (y i) j)]
  simp_rw [he]
  split
  next h =>
    subst t
    simp
  next h =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem rank_le [Fintype Y] (f : X → Y → Bool) (s d : ℕ)
    (z : (Fin s → Bool) ≃ Fin (2^s)) :
    (commMatrix (table f s d z)).rank ≤ 2^(s+d)*((commMatrix f).rank+1)^s := by
  obtain ⟨I,_,a,b,hi,he⟩ := indicators f
  let J := (Fin s → Bool) × Paths.Bits d × (Fin s → I)
  let L : Matrix (Input X s d) J ℝ := Matrix.of fun x u =>
    if u.2.1 = x.2 (z u.1) then ∏ i, a (x.1 i) (u.2.2 i) else 0
  let R : Matrix J (Input Y s d) ℝ := Matrix.of fun u y =>
    (∏ i, b (u.1 i) (y.1 i) (u.2.2 i)) *
        commMatrix (SlotTable.parity d) u.2.1 (y.2 (z u.1))
  have h : commMatrix (table f s d z) = L * R := by
    ext x y
    rw [Matrix.mul_apply,Fintype.sum_prod_type]
    have ha (t : Fin s → Bool) :
        (∑ u, L x (t,u) * R (t,u) y) =
          (if (fun i => f (x.1 i) (y.1 i)) = t then (1:ℝ) else 0) *
          commMatrix (SlotTable.parity d) (x.2 (z t)) (y.2 (z t)) := by
      rw [Fintype.sum_prod_type,sum_eq_single_of_mem (x.2 (z t)) (mem_univ _)]
      · simp only [L,R,of_apply,ite_true,← mul_assoc,← Finset.sum_mul]
        rw [address he]
      intro w _ hw
      simp [L,hw]
    simp_rw [ha]
    rw [sum_eq_single_of_mem (fun i => f (x.1 i) (y.1 i)) (mem_univ _)]
    · rw [ite_eq_left rfl,one_mul]
      rfl
    intro t _ ht
    rw [ite_eq_right (Ne.symm ht),zero_mul]
  rw [h]
  apply (rank_mul_le_left L R).trans
  apply (rank_le_card_width L).trans
  simp [J,Paths.Bits,Paths.Word,hi,pow_add,Nat.mul_assoc]

end LogRank.RelayCost
