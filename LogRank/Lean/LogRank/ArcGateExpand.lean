module

public import LogRank.ArcGateMixed

/-! Symmetry of the correction combines the two orientations of each mixed term. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
variable {Z : Type} [Fintype Z] {d : ℕ}
    {f g : Coef Z d} {G H J P : Op Z d} {B : Bi Z d}

namespace GateProof

theorem reverse_weave (hb : ∀ i a b, B i (a,b) = B i (b,a))
    (R S : Bi Z d) (f g : Coef Z d) :
    B *ᵥ weave R S (cut Z d *ᵥ f) (cut Z d *ᵥ g) =
    B *ᵥ weave S R (cut Z d *ᵥ f) (cut Z d *ᵥ g) := by
  funext i
  refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun ⟨a,b⟩ => ?_
  simp only [Equiv.prodComm_apply,Prod.swap]
  rw [hb i a b,weave_swap R S f g a b]

theorem inserts_pair (x y : Branch Z d → ℝ) :
    inserts Z d *ᵥ Moment.tens x y =
    liftL (Arc.link Z d) *ᵥ Moment.tens (nextArm Z d *ᵥ x) (firstArm Z d *ᵥ y) +
    liftR (Arc.link Z d) *ᵥ Moment.tens (firstArm Z d *ᵥ x) (nextArm Z d *ᵥ y) +
    (1/2:ℝ) • (liftBoth (Arc.link Z d) *ᵥ
      Moment.tens (nextArm Z d *ᵥ x) (nextArm Z d *ᵥ y)) := by
  simp only [inserts,add_mulVec,smul_mulVec,← mulVec_mulVec,kron_tens]

theorem forked_product (hb : ∀ i a b, B i (a,b) = B i (b,a)) (h : Fits f g) :
    (1/2:ℝ) • (B *ᵥ (forked Z d)ᵀ *ᵥ concat (clean f) (clean g)) =
    B *ᵥ Moment.tens ((stem Z d)ᵀ *ᵥ f) ((stem Z d)ᵀ *ᵥ g) +
    B *ᵥ inserts Z d *ᵥ Moment.tens ((bundle Z d)ᵀ *ᵥ f) ((bundle Z d)ᵀ *ᵥ g) := by
  rw [weave_concat h,branches]
  simp only [weave_addL,weave_addR,weave_LL,weave_RR,zero_add,add_zero,mulVec_add]
  rw [reverse_weave hb (dropL Z d) (dropR Z d),
      reverse_weave hb (shared (stem Z d)) (dropR Z d),
      reverse_weave hb (shared (stem Z d)) (dropL Z d)]
  simp only [weave_RL,weave_RS,weave_LS,weave_SS,stem_clean,forked_clean,inserts_pair,
    firstArm_bundle,nextArm_bundle,mulVec_add,mulVec_smul]
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

end GateProof

end LogRank.Square.Fast.Arc
