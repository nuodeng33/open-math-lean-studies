module

public import LogRank.ExchangeTurn

/-! For the actual projected product, turnover puts the residual next to the Hankel matrix. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Exchange

open Finset Matrix Moment Compression
open scoped Classical
variable {A I J V O : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype V] [Fintype O]
    {δ : ℝ}

open Jet Square
variable {Z : Type} [Fintype Z] {d : ℕ} {H P : Op Z d} {v : Key Z d → ℝ} {s t : ℝ}

def support (Z : Type) (d : ℕ) : Op Z d :=
  diagonal (fun a => present a)

theorem support_apply (x : Key Z d → ℝ) :
    support Z d *ᵥ x = clean x := by
  funext a
  simp [support,mulVec,dotProduct,diagonal_apply,ite_mul,clean]

theorem support_short (Z : Type) [Fintype Z] (d : ℕ) :
    Cost (support Z d) 1 := by
  intro x
  rw [support_apply,one_mul]
  exact clean_bound x

def link (H P : Op Z d) :=
  shared H * kronecker (1-P) (1 : Op Z d)

theorem link_turn {C : Op Z d} (hH : H = hankel v * C) (hP : Pᵀ = P) :
    turn (link H P) =
      ((1-P) * hankel v) * merge Z d * kronecker (support Z d) C := by
  apply triple_ext
  intro y z x
  rw [turn_dot,link,← mulVec_mulVec,kron_tens,one_mulVec,shared_pair,adjoint,
    transpose_transpose,hH,← mulVec_mulVec,hankel_product,← mulVec_mulVec,kron_tens,
    support_apply,← mulVec_mulVec,← mulVec_mulVec,adjoint (1-P),transpose_sub,
    transpose_one,hP]
  rfl

end LogRank.Exchange
