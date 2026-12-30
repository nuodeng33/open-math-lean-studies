module

public import LogRank.BrookChainNorm

/-! Change the free axes and pass a contraction through the singular frame. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Matrix Jet Compression
open scoped Classical
variable {I J L T : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype T]
    {m n h : ℕ}

namespace ChainBound
variable {K D E O : Matrix I I ℝ} {A : Matrix I (I × J) ℝ} {a b c : ℝ}

theorem rotate (A : Matrix I (I × J) ℝ) (O D : Matrix I I ℝ) (C : Matrix J L ℝ) :
    Exchange.turn (O * A * kronecker D C) = Dᵀ * Exchange.turn A * kronecker C Oᵀ := by
  apply Exchange.triple_ext
  intro y z x
  rw [Exchange.turn_dot, ← mulVec_mulVec, kron_tens, ← mulVec_mulVec, adjoint O,
    ← mulVec_mulVec, kron_tens, ← mulVec_mulVec, adjoint Dᵀ, transpose_transpose,
    Exchange.turn_dot]

theorem rotate_outer (A : Matrix I (I × J) ℝ) (O : Matrix I I ℝ) :
    Exchange.turn (O * A) = Exchange.turn A * kronecker (1 : Matrix J J ℝ) Oᵀ := by
  apply Exchange.triple_ext
  intro y z x
  rw [Exchange.turn_dot, ← mulVec_mulVec, adjoint O, ← mulVec_mulVec, kron_tens,
    one_mulVec, Exchange.turn_dot]

theorem put_right {C : Matrix J L ℝ} (h : ChainBound K A a)
    (hb : 0 ≤ b) (hc : Cost C (b^2)) : ChainBound K (putRight A C) (a*b) := by
  obtain ⟨H,he,hs⟩ := h.backward
  have hf := h.forward.comp ((identity_cost I).kron hc zero_le_one) (sq_nonneg _)
  have hr := hs.comp (hc.kron (identity_cost I) (sq_nonneg _)) (sq_nonneg _)
  rw [one_mul, ← mul_pow] at hf
  rw [mul_one, ← mul_pow] at hr
  refine ⟨mul_nonneg h.nn hb,hf,_,?_,hr⟩
  rw [putRight, ← Matrix.mul_assoc, ← Matrix.one_mul (Kᵀ*A), rotate,
    he, transpose_one, Matrix.one_mul, Matrix.mul_assoc]

theorem filter (h : ChainBound K A a) (hd : Cost D 1) (he : Dᵀ * K = K * E)
    (hs : Cost E 1) : ChainBound K (D*A) a := by
  obtain ⟨H,ht,hc⟩ := h.backward
  have ho : Kᵀ * D = Eᵀ * Kᵀ := by
    simpa only [transpose_mul, transpose_transpose] using congrArg Matrix.transpose he
  have hf := hd.comp h.forward zero_le_one
  have hr := hc.comp ((identity_cost J).kron hs zero_le_one) (sq_nonneg _)
  rw [one_mul] at hf
  rw [one_mul, mul_one] at hr
  refine ⟨h.nn,hf,_,?_,hr⟩
  rw [← Matrix.mul_assoc, ho, Matrix.mul_assoc, rotate_outer, ht, transpose_transpose,
    Matrix.mul_assoc]

theorem turn {C : Matrix I I ℝ} (h : ChainBound K A a) (ho : Oᵀ = K * C)
    (hd : Cost (Dᵀ * K) b) (hc : Cost C c) (hb : 0 ≤ b) :
    Cost (Exchange.turn (O * A * kronecker D (1 : Matrix J J ℝ))) (b*a^2*c) := by
  obtain ⟨H,ht,hs⟩ := h.backward
  have hw : O = Cᵀ * Kᵀ := by
    simpa only [transpose_mul, transpose_transpose] using congrArg Matrix.transpose ho
  have hr := (hd.comp hs hb).comp ((identity_cost J).kron hc zero_le_one)
    (mul_nonneg hb (sq_nonneg _))
  rw [one_mul] at hr
  rw [hw, Matrix.mul_assoc Cᵀ, rotate, ht, transpose_transpose, ← Matrix.mul_assoc]
  exact hr

end ChainBound

end LogRank.Square.Fast.Brook
