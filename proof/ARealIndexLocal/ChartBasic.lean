module

public import ARealIndexLocal.LinearMatrix
public import AQuadric.Hessian

@[expose] public section

namespace MultiplicationBudget.ARealIndexLocal
open AQuadric AQuadric.Input
open Filter Topology
noncomputable section

variable (d : Input ℝ)

def chartField (p : ℝ × ℝ) : ℝ × ℝ := (d.ru p.1 p.2,d.rl p.1 p.2)

set_option maxRecDepth 4096 in
theorem chartField_differentiable (u l : ℝ) (hu : u ≠ 0) :
    DifferentiableAt ℝ (chartField d) (u,l) := by
  have htwo : (2:ℝ)*u ≠ 0 := mul_ne_zero (by norm_num) hu
  have hw : DifferentiableAt ℝ (fun p : ℝ × ℝ => d.wChart p.1 p.2) (u,l) := by
    unfold wChart conic
    fun_prop (disch := assumption)
  unfold chartField ru rl
  unfold du dw dl normal
  fun_prop (disch := assumption)

def chartMatrix (u l : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  lin2 (deriv (fun x => d.ru x l) u) (deriv (d.ru u) l)
    (deriv (fun x => d.rl x l) u) (deriv (d.rl u) l)

def chartInverse (u l : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  inv2 (deriv (fun x => d.ru x l) u) (deriv (d.ru u) l)
    (deriv (fun x => d.rl x l) u) (deriv (d.rl u) l)

theorem chartMatrix_deriv (u l : ℝ) (hu : u ≠ 0) :
    HasFDerivAt (chartField d) (chartMatrix d u l) (u,l) :=
  matrix_fderiv _ _ u l (chartField_differentiable d u l hu)

theorem chartInverse_left (u l : ℝ) (h : d.hessian u l ≠ 0) :
    ∀ p, chartInverse d u l (chartMatrix d u l p)=p :=
  inv2_left _ _ _ _ h

end
end MultiplicationBudget.ARealIndexLocal
