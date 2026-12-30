module

public import LogRank.SquareSlotLink
public import LogRank.TraceFactor

/-! Joint powers preserve the scalar Gram entries at every degree. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Vineyard

open Finset Matrix Compression Square
open scoped Classical

variable {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
    {D : ℕ} {r δ θ : ℝ} {z : X → I → ℝ} {B : Fin D → X → J → ℝ}

/-- A disjoint union of ordered positive powers, with one arbitrary passive label. -/
abbrev Joint (I J : Type) (D : ℕ) :=
  Σ n : Fin D, Tape I (n.val+1) × J

def amplitude (θ : ℝ) (n : ℕ) := (1/2 : ℝ)^(n+1) * θ⁻¹ ^ n

def tensor (D : ℕ) (θ : ℝ) (z : X → I → ℝ) (B : Fin D → X → J → ℝ) :
    Matrix X (Joint I J D) ℝ :=
  Matrix.of fun x p => amplitude θ p.1.val *
    (∏ l, z x (p.2.1 l)) * B p.1 x p.2.2

omit [Fintype X] [Fintype I] [Fintype J] in
theorem tensor_entry (x : X) (n : Fin D) (w : Tape I (n.val+1)) (j : J) :
    tensor D θ z B x ⟨n,w,j⟩ =
      (1/2 : ℝ)^(n.val+1) * θ⁻¹ ^ n.val * (∏ l, z x (w l)) * B n x j := rfl

theorem power_pair (n : ℕ) (u v : I → ℝ) :
    (∑ w : Tape I n, (∏ l, u (w l)) * (∏ l, v (w l))) = (u ⬝ᵥ v)^n := by
  simp only [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun _ : Fin n => fun i => u i * v i),
    prod_const,card_univ,Fintype.card_fin]
  rfl

omit [Fintype X] in
theorem tensor_gram (D : ℕ) (θ : ℝ) (z : X → I → ℝ) (B : Fin D → X → J → ℝ)
    (x y : X) :
    (tensor D θ z B * (tensor D θ z B)ᵀ) x y =
      ∑ n : Fin D, (amplitude θ n.val)^2 *
        (z x ⬝ᵥ z y)^(n.val+1) * (B n x ⬝ᵥ B n y) := by
  rw [Matrix.mul_apply,Fintype.sum_sigma]
  refine sum_congr rfl fun n _ => ?_
  rw [Fintype.sum_prod_type,← power_pair,dotProduct,Finset.mul_sum,sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum,Finset.sum_mul]
  simp only [tensor,transpose_apply,of_apply]
  exact sum_congr rfl fun _ _ => by ring

omit [Fintype X] in
theorem tensor_mul (D : ℕ) (θ : ℝ) (z : X → I → ℝ) (B : Fin D → X → J → ℝ)
    (a : Joint I J D → ℝ) (x : X) :
    (tensor D θ z B *ᵥ a) x = ∑ n : Fin D, amplitude θ n.val *
      ∑ w : Tape I (n.val+1), (∏ l, z x (w l)) * (B n x ⬝ᵥ fun j => a ⟨n,w,j⟩) := by
  rw [Matrix.mulVec,dotProduct,Fintype.sum_sigma]
  refine sum_congr rfl fun n _ => ?_
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [dotProduct,Finset.mul_sum,Finset.mul_sum]
  simp only [tensor,of_apply]
  exact sum_congr rfl fun _ _ => by ring

omit [Fintype X] in
theorem joint_en (a : Joint I J D → ℝ) :
    en a = ∑ n : Fin D, ∑ w : Tape I (n.val+1), en (fun j => a ⟨n,w,j⟩) := by
  rw [en,dotProduct,Fintype.sum_sigma]
  exact sum_congr rfl fun _ _ => Fintype.sum_prod_type _

end LogRank.Vineyard
