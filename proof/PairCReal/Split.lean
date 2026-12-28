module

public import PairCReal.Definitions

/-! PAIR-CHARTS. The sum and difference preserve both real inputs at the two degree-twelve positions. -/
@[expose] public section
namespace MultiplicationBudget.PairCReal
open Filter Topology Set ABCCommon Polynomial PairC PairPrefix
noncomputable section

variable {p : Base} {a : Aux} {N : Six} {x u v : Four} {y : Data}
  {f g P D : ℝ[X]} {b c d e h j : ℝ}

lemma mapped_half : (2:ℝ[X])*C (1/2) = 1 := by
  have h := congrArg (C : ℝ →+* ℝ[X]) (show (2:ℝ)*(1/2) = 1 by norm_num)
  rwa [map_mul,map_ofNat,map_one] at h

lemma difference_product (w X Y : ℝ[X]) :
    (w+C (1/2)*(X+Y))*(w+C (1/2)*(X-Y)) =
      w^2+w*X+C ((4:ℝ)⁻¹)*(X^2-Y^2) := by
  have hs : (C ((4:ℝ)⁻¹) : ℝ[X]) = C (1/2)^2 := by
    rw [←map_pow]
    norm_num
  rw [hs]
  linear_combination w*X*mapped_half

lemma sums_operand (p : Base) (a : Aux) (b : ℝ) :
    operand p (sums p a b) =
    C (a 0)*H p + C b*Lp p + (C (a 1)*X^2+C (a 2)*X) := by
  have he : operand p (sums p a b) = C (a 0)*H p+C b*L p+
    C (a 1+b*p 2)*X^2+C (a 2+b*p 3)*X := rfl
  rw [he,Lp]
  simp only [map_add,map_mul]
  ring

lemma basis_combine (p : Base) (a b : ℝ) (u v w : Six) :
    basisRows p (a • u + b • (v-w)) =
    C a * basisRows p u + C b * (basisRows p v - basisRows p w) := by
  simp only [basisRows,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,map_mul,map_sub,map_add]
  ring

lemma operand_add (p : Base) (u v : Four) :
    operand p (u+v) = operand p u + operand p v := by
  simp only [operand,Pi.add_apply,map_add];ring

lemma operand_sub (p : Base) (u v : Four) :
    operand p (u-v) = operand p u - operand p v := by
  simp only [operand,Pi.sub_apply,map_sub];ring

lemma split (p : Base) (u v : Four) :
    plus p (u+v) (u-v) = factor p u ∧
    minus p (u+v) (u-v) = factor p v := by
  rw [plus,minus,factor,factor,operand_add,operand_sub]
  constructor
  · linear_combination operand p u * mapped_half
  linear_combination operand p v * mapped_half

end
end MultiplicationBudget.PairCReal
