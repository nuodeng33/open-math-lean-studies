import TwinThreshold

namespace RulingTrace
open Finset Equiv
noncomputable section

variable {I : Type*} {G : Type*} [AddCommGroup G] (c : DoubleCover G)

variable [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]

def taggedDirection (z : Positions I c → Bool) (d : Blocks I c → G)
    (i : Blocks I c) : ℤˣ :=
  ((sheet (z (i,false)) * c.eval (-d i)) * (sheet (z (i,true)) * c.eval (d i))) *
    c.eval (-d i)

def weighted (f : (Positions I c → Bool) → ℝ) (w : Wds I c) : ℝ :=
  ∑ z, ∑ d : Blocks I c → G,
     f z * (↑(↑(∏ i, taggedDirection c z d i) : ℤ) : ℝ) *
          (delta (origin I c) (action c d w) : ℝ)

omit [DecidableEq I] [Fintype I] [Fintype G] [DecidableEq G] in
theorem one_factor (z : Positions I c → Bool) (d : Blocks I c → G) (i : Blocks I c) :
    taggedDirection c z d i =
    (sheet (z (i,false)) * sheet (z (i,true))) * c.eval (d i) := by
  have h := reduce_sign c (fun x => sheet (z x)) d i
  have he : (sheet (z (i,false)) * sheet (z (i,true))) * taggedDirection c z d i =
    c.eval (d i) := by
    unfold taggedDirection
    rw [← mul_assoc]
    exact h
  rw [← he,← mul_assoc,Int.units_mul_self,one_mul]

omit [DecidableEq I] [DecidableEq G] in
theorem total_factor (z : Positions I c → Bool) (d : Blocks I c → G) :
    ∏ i, taggedDirection c z d i = orientationBit z * (totalSign I c).eval d := by
  simp only [one_factor]
  rw [prod_mul_distrib]
  apply congrArg (· * (totalSign I c).eval d)
  change _ = (∏ x : Blocks I c × Bool, sheet (z x))
  conv_rhs => rw [Fintype.prod_prod_type]
  refine prod_congr rfl fun i _ => ?_
  simp [mul_comm]

theorem factor_weight (f : (Positions I c → Bool) → ℝ) (w : Wds I c) :
    weighted c f w = contrast f * (traceTable I c w : ℝ) := by
  unfold contrast weighted
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  unfold traceTable sweep
  rw [Int.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [total_factor,Units.val_mul,Int.cast_mul,Int.cast_mul]
  ring

end
end RulingTrace
