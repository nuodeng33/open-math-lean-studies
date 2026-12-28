module

public import AQuadric.ChartDeriv

/-! A-QUADRIC-INFINITY. The signed Jacobian of the two cleared equations recovers the restricted Hessian at a root. -/
@[expose] public section
namespace MultiplicationBudget.AQuadric
noncomputable section

namespace Input

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    (d : Input 𝕜) {u l : 𝕜}

def jacobian (f g : 𝕜 → 𝕜 → 𝕜) (u l : 𝕜) :=
  deriv (fun s => f s l) u * deriv (g u) l - deriv (f u) l * deriv (fun s => g s l) u

def hessian (u l : 𝕜) := jacobian d.ru d.rl u l

lemma partials (hu : u ≠ 0) (l : 𝕜) :
    DifferentiableAt 𝕜 (fun s => d.ru s l) u ∧ DifferentiableAt 𝕜 (d.ru u) l ∧
    DifferentiableAt 𝕜 (fun s => d.rl s l) u ∧ DifferentiableAt 𝕜 (d.rl u) l := by
  have hx : (2:𝕜)*u ≠ 0 := mul_ne_zero (by norm_num) hu
  have hw := (d.chart_u hu l).differentiableAt
  have hw' := (d.chart_l u l).differentiableAt
  refine ⟨?_,?_,?_,?_⟩
  all_goals first | unfold ru | unfold rl
  all_goals first | unfold du dw | unfold dl dw
  all_goals try unfold normal
  all_goals fun_prop (disch := assumption)

theorem determinant (hu : u ≠ 0) (hx : d.fx u l = 0) (hy : d.fy u l = 0) :
    u * jacobian d.fx d.fy u l = 2*u^8*d.hessian u l := by
  have ha : d.ru u l = 0 := (mul_eq_zero.mp hx).resolve_left (pow_ne_zero 4 hu)
  have hb : d.rl u l = 0 :=
    (mul_eq_zero.mp hy).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 3 hu))
  obtain ⟨h₁,h₂,h₃,h₄⟩ := d.partials hu l
  have idu := hasDerivAt_id' u
  have a : deriv (fun s => d.fx s l) u = u^4 * deriv (fun s => d.ru s l) u := by
    simpa [ha] using! ((idu.pow 4).mul h₁.hasDerivAt).deriv
  have b : deriv (d.fx u) l = u^4 * deriv (d.ru u) l :=
    (h₂.hasDerivAt.const_mul _).deriv
  have c : deriv (fun s => d.fy s l) u = 2*u^3 * deriv (fun s => d.rl s l) u := by
    simpa [hb] using! (((idu.pow 3).const_mul 2).mul h₃.hasDerivAt).deriv
  have e : deriv (d.fy u) l = 2*u^3 * deriv (d.rl u) l :=
    (h₄.hasDerivAt.const_mul _).deriv
  rw [jacobian,a,b,c,e,hessian,jacobian]
  ring

end Input

end
end MultiplicationBudget.AQuadric
