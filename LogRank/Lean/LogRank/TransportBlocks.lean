module

public import LogRank.TraceVariation

/-! Directional tests on a family of Gram matrices. The second
index is the label, the first is the vector coordinate. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

variable {B₀ D₀ : X → Matrix I I ℝ} {K L : Matrix X X ℝ} [DecidableEq X] [DecidableEq I]

def liftM (I : Type) [DecidableEq I] (A : Matrix X X ℝ) : Matrix (I × X) (I × X) ℝ :=
  Matrix.of fun i j => if i.1 = j.1 then A i.2 j.2 else 0

omit [DecidableEq X] in
theorem lift_product (A B : Matrix X X ℝ) :
    liftM I (A*B) = liftM I A * liftM I B := by
  ext ⟨i,x⟩ ⟨j,y⟩
  by_cases hij : i=j
  · subst j
    simp [Matrix.mul_apply,liftM,Fintype.sum_prod_type_right,ite_mul]
  simp [Matrix.mul_apply,liftM,Fintype.sum_prod_type_right,ite_mul,hij]

omit [Fintype I] [Fintype X] [DecidableEq X] in
theorem lift_t (A : Matrix X X ℝ) : (liftM I A)ᵀ = liftM I Aᵀ := by
  ext ⟨i,x⟩ ⟨j,y⟩
  simp [liftM,eq_comm]

theorem lift_pos (h : K.PosSemidef) : (liftM I K).PosSemidef := by
  obtain ⟨R,hr,he⟩ := root_exists h
  rw [← he,lift_product]
  apply psd_square
  rw [lift_t,sym hr]

theorem block_pos (h : ∀ x, (B₀ x).PosSemidef) : (blockDiagonal B₀).PosSemidef := by
  choose R hr he using fun x => root_exists (h x)
  rw [show B₀ = fun x => R x * R x from funext fun x => (he x).symm,blockDiagonal_mul]
  apply psd_square
  rw [blockDiagonal_transpose]
  exact congrArg _ (funext fun x => sym (hr x))

omit [DecidableEq I] in
theorem block_short (h : ∀ x, short (D₀ x)) : short (blockDiagonal D₀) := by
  intro v
  have hu (i : I) (x : X) : (blockDiagonal D₀ *ᵥ v) (i,x) =
      (D₀ x *ᵥ (fun j => v (j,x))) i := by
    simp [mulVec,dotProduct,Fintype.sum_prod_type_right,blockDiagonal_apply,ite_mul]
  simp only [dotProduct,Fintype.sum_prod_type_right,hu]
  exact sum_le_sum fun x _ => h x (fun j => v (j,x))

end LogRank.Angle
