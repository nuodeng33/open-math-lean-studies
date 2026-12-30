module

public import LogRank.ArcGateExpand
public import LogRank.ArcGateMove
public import LogRank.ArcGateBound

/-! Put the common projection on the exposed leg before comparing dials. -/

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

def partL (G J : Op Z d) (t : ℝ) :=
  twist (pairL Z d) G (G * Arc.link Z d * kronecker J (patch G J t))

def partR (G J : Op Z d) (t : ℝ) :=
  twist (pairR Z d) G (G * Arc.link Z d * kronecker (patch G J t) J)

def partBoth (G J : Op Z d) :=
  twist (pairBoth Z d) (G * Arc.link Z d * kronecker J J)
    (G * Arc.link Z d * kronecker J J)

theorem first_vec (G J : Op Z d) (t : ℝ) (x : Branch Z d → ℝ) :
    firstArm Z d *ᵥ dial G J t *ᵥ x = patch G J t *ᵥ firstArm Z d *ᵥ x := by
  rw [mulVec_mulVec,first_dial,← mulVec_mulVec]

theorem next_vec (G J : Op Z d) (t : ℝ) (x : Branch Z d → ℝ) :
    nextArm Z d *ᵥ dial G J t *ᵥ x = t • (kronecker J J *ᵥ nextArm Z d *ᵥ x) := by
  rw [mulVec_mulVec,next_dial,← mulVec_mulVec,smul_mulVec]

theorem tens_left {I A : Type} (x : I → ℝ) (y : A → ℝ) (t : ℝ) :
    Moment.tens (t • x) y = t • Moment.tens x y := by
  funext p
  exact mul_assoc _ _ _

theorem tens_right {I A : Type} (x : I → ℝ) (y : A → ℝ) (t : ℝ) :
    Moment.tens x (t • y) = t • Moment.tens x y := by
  funext p
  exact mul_left_comm (x p.1) t (y p.2)

theorem mixed_apply (hgj : G*J = G) (t : ℝ) (x y : Branch Z d → ℝ) :
    mixedGate G J t *ᵥ Moment.tens x y =
      t • (partL G J t *ᵥ Moment.tens (nextArm Z d *ᵥ x) (firstArm Z d *ᵥ y)) +
      t • (partR G J t *ᵥ Moment.tens (firstArm Z d *ᵥ x) (nextArm Z d *ᵥ y)) +
      (1/2:ℝ) • (t^2 • (partBoth G J *ᵥ
        Moment.tens (nextArm Z d *ᵥ x) (nextArm Z d *ᵥ y))) := by
  rw [mixedGate,← mulVec_mulVec,kron_tens,← mulVec_mulVec,inserts_pair]
  simp only [first_vec,next_vec,tens_left,tens_right,mulVec_smul,mulVec_add]
  rw [← kron_tens (kronecker J J) (patch G J t),← kron_tens (patch G J t) (kronecker J J),
    ← kron_tens (kronecker J J) (kronecker J J)]
  rw [mulVec_mulVec _ (liftL _),mulVec_mulVec,← Matrix.mul_assoc _ (liftL _),moveL]
  rw [mulVec_mulVec _ (liftR _),mulVec_mulVec,← Matrix.mul_assoc _ (liftR _),moveR]
  rw [mulVec_mulVec _ (liftBoth _),mulVec_mulVec,← Matrix.mul_assoc _ (liftBoth _),moveBoth,hgj]
  simp only [partL,partR,partBoth,smul_smul,sq]

end GateProof

end LogRank.Square.Fast.Arc
