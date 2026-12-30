module

public import LogRank.ChoiceCore
public import LogRank.TwinMinorCost
import Mathlib.Data.Fintype.Option

/-! The two bit tests share a constant plus two signed copies of the
same column model. This gives 2*r+1 indices per address coordinate. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ChoiceTree

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y A B : Type}

theorem bit_expansion [Fintype Y] (f : X → Y → Bool) :
    ∃ (I : Type) (_ : Fintype I) (bit : I → Bool) (u : X → I → ℝ) (v : Y → I → ℝ),
      Fintype.card I = 2*(commMatrix f).rank+1 ∧
      ∀ x y (c : Bool → ℝ), (∑ j, u x j * v y j * c (bit j)) = c (f x y) := by
  obtain ⟨e,U,_,h⟩ := TwinMinor.basis_model f
  let I := Option (Fin (bitMatrix f).rank × Bool)
  let bit : I → Bool := fun
    | none => false
    | some j => j.2
  let u (x : X) : I → ℝ := fun
    | none => 1
    | some j => if f x (e j.1) then 1 else 0
  let v (y : Y) : I → ℝ := fun
    | none => 1
    | some j => if j.2 then U y j.1 else -U y j.1
  refine ⟨I,inferInstance,bit,u,v,by simp [I,matrix_eq,Nat.mul_comm],?_⟩
  intro x y c
  have he : (∑ i, (if f x (e i) then (1:ℝ) else 0) * U y i) = bitMatrix f x y := by
    rw [h]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,bit,u,v,ite_true,Bool.false_eq_true,ite_false,mul_neg,
    sum_add_distrib,← Finset.sum_mul,sum_neg_distrib,he]
  cases hf : f x y <;> simp [bitMatrix,hf]

theorem word_expansion {I : Type} [Fintype I] {f : X → Y → Bool}
    {bit : I → Bool} {u : X → I → ℝ} {v : Y → I → ℝ}
    (h : ∀ x y (c : Bool → ℝ), (∑ j, u x j * v y j * c (bit j)) = c (f x y))
    {m : ℕ} (x : Fin m → X) (y : Fin m → Y) (w : (Fin m → Bool) → ℝ) :
    (∑ a : Fin m → I, (∏ i, u (x i) (a i) * v (y i) (a i)) * w (bit ∘ a)) =
      w (fun i => f (x i) (y i)) := by
  induction m with
  | zero =>
    rw [Fintype.sum_unique]
    simp only [Finset.univ_eq_empty,prod_empty,one_mul]
    exact congrArg w (Subsingleton.elim _ _)
  | succ m ih =>
    let E : I × (Fin m → I) ≃ (Fin (m+1) → I) := Fin.consEquiv (fun _ => I)
    rw [← Equiv.sum_comp E,Fintype.sum_prod_type]
    have hbit (j : I) (a : Fin m → I) :
        bit ∘ E (j,a) = Fin.cons (bit j) (bit ∘ a) := by
      funext i
      cases i using Fin.cases <;> simp [E]
    have hx (j : I) :
        (∑ a : Fin m → I, (∏ i, u (x i) (E (j,a) i) * v (y i) (E (j,a) i)) *
          w (bit ∘ E (j,a))) =
        u (x 0) j * v (y 0) j * w (Fin.cons (bit j) (fun i => f (x i.succ) (y i.succ))) := by
      simp only [hbit,Fin.prod_univ_succ]
      change (∑ a : Fin m → I, (u (x 0) j * v (y 0) j *
        (∏ i, u (x i.succ) (a i) * v (y i.succ) (a i))) *
        w (Fin.cons (bit j) (bit ∘ a))) = _
      simp only [mul_assoc (u (x 0) j * v (y 0) j),← Finset.mul_sum]
      rw [ih (fun i => x i.succ) (fun i => y i.succ) (fun z => w (Fin.cons (bit j) z))]
    simp only [hx]
    rw [h (x 0) (y 0) (fun b => w (Fin.cons b (fun i => f (x i.succ) (y i.succ))))]
    exact congrArg w (Fin.cons_self_tail (fun i => f (x i) (y i)))

end LogRank.ChoiceTree
