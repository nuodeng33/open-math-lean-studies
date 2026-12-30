import KSFullCSOperator

namespace KSChern
open KSFull KSClifford KSTorus Finset
open scoped Matrix Matrix.Norms.Operator ContDiff
noncomputable section

variable {N : Type*}

open KSEnergy

def first (X : End N) : End N := (1/2:ℂ) • (X-Xᴴ)
def second (X : End N) : End N := (-Complex.I/2) • (X+Xᴴ)

theorem firstAdd (X Y : End N) : first (X+Y) = first X + first Y := by
  rw [first,first,first,Matrix.conjTranspose_add,add_sub_add_comm,smul_add]

theorem secondAdd (X Y : End N) : second (X+Y) = second X + second Y := by
  rw [second,second,second,Matrix.conjTranspose_add,add_add_add_comm,smul_add]

theorem firstRead {X Y : End N} (x : Xᴴ = -X) (y : Yᴴ = -Y) :
    first (X + Complex.I • Y) = X := by
  rw [first,Matrix.conjTranspose_add,x,Matrix.conjTranspose_smul,y,
    Complex.star_def,Complex.conj_I,neg_smul,smul_neg,neg_neg,add_sub_add_right_eq_sub]
  module

theorem secondRead {X Y : End N} (x : Xᴴ = -X) (y : Yᴴ = -Y) :
    second (X + Complex.I • Y) = Y := by
  rw [second,Matrix.conjTranspose_add,x,Matrix.conjTranspose_smul,y,
    Complex.star_def,Complex.conj_I,neg_smul,smul_neg,neg_neg,add_add_add_comm X,
    add_neg_cancel,zero_add,←two_smul ℂ,smul_smul,smul_smul]
  rw [show -Complex.I/2 * 2 * Complex.I = 1 by
      rw [div_mul_cancel₀ _ (by norm_num),neg_mul,Complex.I_mul_I,neg_neg],one_smul]

theorem reconstruct (X : End N) : first X + Complex.I • second X = X := by
  rw [first,second,smul_smul,show Complex.I * (-Complex.I / 2) = 1/2 by
    rw [←mul_div_assoc,mul_neg,Complex.I_mul_I,neg_neg]]
  module

def symbol (N : Type*) [Fintype N] [DecidableEq N] :
    Ops N →+ (T C → Colour N → M ℝ × M ℝ) where
  toFun f t i := (
    Matrix.of fun j k => component i (first ((readSquare f j k).val (chosen t))),
    Matrix.of fun j k => component i (second ((readSquare f j k).val (chosen t))))
  map_zero' := by
    funext t i
    refine Prod.ext ?_ ?_
    · ext j k
      change component i (first 0) = 0
      simp [first]
    ext j k
    change component i (second 0) = 0
    simp [second]
  map_add' f g := by
    funext t i
    refine Prod.ext ?_ ?_
    · ext j k
      exact (congrArg (component i) (firstAdd ((readSquare f j k).val (chosen t))
        ((readSquare g j k).val (chosen t)))).trans (map_add _ _ _)
    ext j k
    exact (congrArg (component i) (secondAdd ((readSquare f j k).val (chosen t))
      ((readSquare g j k).val (chosen t)))).trans (map_add _ _ _)

variable [Fintype N]

theorem componentsSeparate {X : End N} (p : ∀ i, component i X=0) : X = 0 := by
  ext i j
  exact Complex.ext (p (i,j,false)) (p (i,j,true))

end
end KSChern
