module

public import LogRank.ArcBase

/-! The branch has one positive component and one ordered pair of positive components. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
variable {Z : Type} [Fintype Z] {d : ℕ}
    {f g : Coef Z d} {G H J P : Op Z d} {B : Bi Z d}

def firstArm (Z : Type) (d : ℕ) : Matrix (Key Z d) (Branch Z d) ℝ :=
  Matrix.fromCols 1 0

def nextArm (Z : Type) (d : ℕ) : Matrix (Duo Z d) (Branch Z d) ℝ :=
  Matrix.fromCols 0 1

def liftL (M : Bi Z d) : Matrix (Duo Z d) (Duo Z d × Key Z d) ℝ :=
  Matrix.of fun p q => (if p.1 = q.1.1 then 1 else 0) * M p.2 (q.1.2,q.2)

def liftR (M : Bi Z d) : Matrix (Duo Z d) (Key Z d × Duo Z d) ℝ :=
  Matrix.of fun p q => (if p.1 = q.2.1 then 1 else 0) * M p.2 (q.1,q.2.2)

def liftBoth (M : Bi Z d) : Matrix (Duo Z d) (Duo Z d × Duo Z d) ℝ :=
  Matrix.of fun p q => M p.1 (q.1.1,q.2.1) * M p.2 (q.1.2,q.2.2)

def inserts (Z : Type) [Fintype Z] (d : ℕ) :
    Matrix (Duo Z d) (Branch Z d × Branch Z d) ℝ :=
  liftL (Arc.link Z d) * kronecker (nextArm Z d) (firstArm Z d) +
  liftR (Arc.link Z d) * kronecker (firstArm Z d) (nextArm Z d) +
  (1/2 : ℝ) • (liftBoth (Arc.link Z d) * kronecker (nextArm Z d) (nextArm Z d))

def gate (B : Bi Z d) (G : Op Z d) :
    Matrix (Key Z d) (Branch Z d × Branch Z d) ℝ :=
  G * ((Arc.link Z d - B) * kronecker (firstArm Z d) (firstArm Z d) - B * inserts Z d)

theorem firstArm_apply (x : Branch Z d → ℝ) :
    firstArm Z d *ᵥ x = fun i => x (.inl i) := by
  funext i
  simp [firstArm,mulVec,dotProduct,Fintype.sum_sum_type,Matrix.one_apply,ite_mul]

theorem nextArm_apply (x : Branch Z d → ℝ) :
    nextArm Z d *ᵥ x = fun i => x (.inr i) := by
  funext i
  simp [nextArm,mulVec,dotProduct,Fintype.sum_sum_type,Matrix.one_apply,ite_mul]

theorem firstArm_bundle (x : Coef Z d) :
    firstArm Z d *ᵥ (bundle Z d)ᵀ *ᵥ x = (stem Z d)ᵀ *ᵥ x := by
  rw [firstArm_apply]
  rfl

theorem nextArm_bundle (x : Coef Z d) :
    nextArm Z d *ᵥ (bundle Z d)ᵀ *ᵥ x = (forked Z d)ᵀ *ᵥ x := by
  rw [nextArm_apply]
  rfl

end LogRank.Square.Fast.Arc
