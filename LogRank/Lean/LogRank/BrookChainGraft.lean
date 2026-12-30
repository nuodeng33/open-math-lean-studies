module

public import LogRank.BrookChainRotate

/-! A composition reads its second tape block first when turned. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Matrix Jet Compression
open scoped Classical
variable {I J L T : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype T]
    {m n h : ℕ}

namespace ChainBound
variable {K : Matrix I I ℝ} {A : Matrix I (I × J) ℝ} {B : Matrix I (I × L) ℝ}
    {a b : ℝ}

def back (e : J × L ≃ T) (F : Matrix I (J × I) ℝ)
    (H : Matrix I (L × I) ℝ) : Matrix I (T × I) ℝ :=
  (F * kronecker (1 : Matrix J J ℝ) H).submatrix id
    ((e.symm.prodCongr (Equiv.refl I)).trans (Equiv.prodAssoc J L I))

omit [Fintype L] [Fintype T] in
theorem back_apply (e : J × L ≃ T) (F : Matrix I (J × I) ℝ)
    (H : Matrix I (L × I) ℝ) (i o : I) (j : J) (l : L) :
    back e F H i (e (j,l),o) = ∑ k, F i (j,k) * H k (l,o) := by
  change (F * kronecker (1 : Matrix J J ℝ) H) i ((e.symm (e (j,l))).1,
    (e.symm (e (j,l))).2,o) = _
  rw [e.symm_apply_apply]
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, ite_mul, mul_ite]

omit [Fintype J] [Fintype T] in
theorem graft_post (O : Matrix I I ℝ) (e : J × L ≃ T) (A : Matrix I (I × J) ℝ)
    (B : Matrix I (I × L) ℝ) :
    O * graft e A B = graft e A (O * B) := by
  ext o ⟨i,t⟩
  obtain ⟨⟨j,l⟩,rfl⟩ := e.surjective t
  rw [Matrix.mul_apply, graft_apply]
  simp only [graft_apply, Matrix.mul_apply, mul_sum, sum_mul, mul_assoc]
  rw [sum_comm]

omit [Fintype L] [Fintype T] in
theorem back_post (O : Matrix I I ℝ) (e : J × L ≃ T) (F : Matrix I (J × I) ℝ)
    (H : Matrix I (L × I) ℝ) :
    O * back e F H = back e (O * F) H := by
  ext i ⟨t,o⟩
  obtain ⟨⟨j,l⟩,rfl⟩ := e.surjective t
  rw [Matrix.mul_apply, back_apply]
  simp only [back_apply, Matrix.mul_apply, mul_sum, sum_mul, mul_assoc]
  rw [sum_comm]

theorem compose (e : J × L ≃ T) (h : ChainBound K A a) (g : ChainBound K B b) :
    ChainBound K (graft e A B) (a*b) := by
  obtain ⟨F,hf,cf⟩ := h.backward
  obtain ⟨H,hh,ch⟩ := g.backward
  have hu := g.forward.comp (h.forward.kron (identity_cost L) (sq_nonneg _)) (sq_nonneg _)
  have ht := cf.comp ((identity_cost J).kron ch zero_le_one) (sq_nonneg _)
  rw [mul_one, mul_comm (b^2), ← mul_pow] at hu
  rw [one_mul, ← mul_pow] at ht
  refine ⟨mul_nonneg h.nn g.nn,permuted_cost _ hu, back e F H, ?_,permuted_cost _ ht⟩
  rw [graft_post, back_post, ← hf]
  ext i ⟨t,o⟩
  obtain ⟨⟨j,l⟩,rfl⟩ := e.surjective t
  change graft e A (Kᵀ * B) o (i,e (j,l)) =
    back e (Exchange.turn (Kᵀ * A)) H i (e (j,l),o)
  have hr (u : I) : (Kᵀ * B) o (u,l) = ∑ v, K u v * H v (l,o) := by
    change Exchange.turn (Kᵀ * B) u (l,o) = _
    rw [hh, Matrix.mul_apply]
  rw [graft_apply, back_apply]
  simp only [hr, Exchange.turn, of_apply, Matrix.mul_apply, transpose_apply, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end ChainBound

end LogRank.Square.Fast.Brook
