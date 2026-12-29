module

public import LogRank.BlockTiltCopies

/-! Summing placements costs the block length in squared norm by orthogonality. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockTilt

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real
variable {s t l α β ρ γ : ℝ}

variable [Fintype I]

variable [Fintype J] {a : X → I → ℝ}
  {z L : X → J → ℝ} {V : X → (I → ℝ) → J → ℝ}

theorem Copies.more (H : Copies a s m z L V) (hs : 1 ≤ s) (ha : ∀ x, a x ⬝ᵥ a x = 1) :
    Copies a s (m+1)
      (fun x => tensor (point s (a x)) (z x)) (fun x => tensor (point s (a x)) (L x))
      (fun x v => tensor (slope s (a x) v) (z x) + tensor (point s (a x)) (V x v)) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [Fintype.card_prod,Fintype.card_sum,Fintype.card_unit,H.size,pow_succ' _ (m+1),add_comm 1]
  · intro x i
    rw [mul_dot,H.joint,pow_succ' _ (m+1)]
    rfl
  · intro x i
    rw [mul_dot,H.fixed,pow_succ']
    rfl
  · intro x
    rw [mul_dot,point_unit hs (ha x),H.mass,one_mul]
  · intro x i v
    rw [add_dotProduct,mul_dot,mul_dot,H.joint,H.read,slope_point hs,Nat.cast_add,
      Nat.cast_one,pow_succ _ m,overlap]
    ring
  intro x v
  have hz : tensor (slope s (a x) v) (z x) ⬝ᵥ tensor (point s (a x)) (V x v) = 0 := by
    rw [mul_dot,slope_point hs,sub_self,dotProduct_zero,zero_mul]
  rw [orthogonal _ _ hz,mul_dot,mul_dot,H.unit hs ha,point_unit hs (ha x),
    mul_one,one_mul,Nat.cast_add,Nat.cast_one]
  exact (add_le_add (slope_sq hs (ha x) v) (H.bound x v)).trans_eq (by ring)

omit [Fintype J] in
theorem copies (hs : 1 ≤ s) (ha : ∀ x, a x ⬝ᵥ a x = 1) (m : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (z L : X → W → ℝ) (V : X → (I → ℝ) → W → ℝ),
      Copies a s m z L V := by
  induction m with
  | zero => exact ⟨_,inferInstance,_,_,_,first hs ha⟩
  | succ m ih =>
    obtain ⟨W,_,z,L,V,H⟩ := ih
    exact ⟨_,inferInstance,_,_,_,H.more hs ha⟩

end LogRank.BlockTilt
