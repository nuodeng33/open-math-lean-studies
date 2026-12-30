module

public import LogRank.BrookBandBasis
public import LogRank.ExchangeLink

/-! The turned product factors through a full weighted word multiplication. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Matrix Jet Compression
open scoped Classical
variable {Z : Type} [Fintype Z] {d : ℕ} {v : Coef Z d}

open Sobolev
variable {A B C H : Op Z d} {a b : ℝ}

theorem weighted_turn (hv : central v) (he : B = kernel v * C) :
    Exchange.turn (Bᵀ * product Z d * kronecker A H) =
      Aᵀ * kernel v * Sobolev.join Z d * kronecker (Exchange.support Z d * H) C := by
  apply Exchange.triple_ext
  intro y z x
  have hb : center Z d * B = B := by
    rw [he,← Matrix.mul_assoc,center_kernel hv]
  have hl := apply_kernel he.symm (A *ᵥ x) (H *ᵥ y) z
  rw [blend_pair,shared_pair,transpose_mul,down_symm,← mulVec_mulVec,
    adjoint,transpose_transpose] at hl
  rw [Exchange.turn_dot,← mulVec_mulVec,kron_tens,← mulVec_mulVec,adjoint,
    transpose_transpose,product,← mulVec_mulVec,adjoint,center_symm,mulVec_mulVec,hb,
    link_pair,hl,← mulVec_mulVec,kron_tens,← mulVec_mulVec,
    ← mulVec_mulVec,← mulVec_mulVec,Exchange.support_apply,adjoint Aᵀ,transpose_transpose]
  rw [Sobolev.join,← mulVec_mulVec,kron_tens,← mulVec_mulVec,attached,up_clean,concat]

theorem weighted_turn_cost (hv : central v) (he : B = kernel v * C)
    (ha : Cost (Aᵀ * kernel v) a) (hc : Cost C b) (hh : Moment.Contractive H)
    (hn : 0 ≤ a) : Cost (Exchange.turn (Bᵀ * product Z d * kronecker A H)) (a*8*b) := by
  have hs := (Exchange.support_short Z d).comp (cost_one hh) zero_le_one
  have h := (ha.comp join_cost hn).comp (hs.kron hc (by norm_num)) (by positivity)
  rw [weighted_turn hv he]
  simpa only [one_mul] using h

end LogRank.Square.Fast.Brook
