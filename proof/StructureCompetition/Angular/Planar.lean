module

public import StructureCompetition.Angular.Rays

/-! Homogeneous coordinate pairs of a common degree in the coefficient chart p(t)=f(1,t). -/

@[expose] public section

namespace StructureCompetition.Angular
open Filter Topology Set
noncomputable section

open Real

open Polynomial
open scoped Polynomial

def evaluate (d : ℕ) (p : ℂ[X]) (z : ℂ) :=
  ∑ i∈Finset.range (d+1), p.coeff i*(z.re:ℂ)^(d-i)*(z.im:ℂ)^i

def Planar (d : ℕ) (f : ℂ → ℂ) := ∃ p : ℂ[X], p.natDegree≤d ∧ f=evaluate d p

variable {d : ℕ} {p : ℂ[X]} {f : ℂ → ℂ}

theorem evaluate_continuous (d : ℕ) (p : ℂ[X]) : Continuous (evaluate d p) := by
  unfold evaluate
  fun_prop

theorem Planar.continuous (h : Planar d f) : Continuous f := by
  obtain ⟨p,_,rfl⟩ := h
  exact evaluate_continuous d p

theorem evaluate_scale (d : ℕ) (p : ℂ[X]) (r : ℝ) (z : ℂ) :
    evaluate d p (r • z)=r^d • evaluate d p z := by
  rw [evaluate,evaluate,Finset.smul_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hl := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [Complex.real_smul,Complex.re_ofReal_mul,Complex.im_ofReal_mul,
    Complex.ofReal_mul,Complex.ofReal_mul,mul_pow,mul_pow,Complex.real_smul,Complex.ofReal_pow,
    show (r:ℂ)^d=(r:ℂ)^(d-j)*r^j by rw [←pow_add,Nat.sub_add_cancel hl]]
  ring

theorem Planar.scale (h : Planar d f) (r : ℝ) (z : ℂ) : f (r • z)=r^d • f z := by
  obtain ⟨p,_,rfl⟩ := h
  exact evaluate_scale d p r z

theorem Planar.homogeneous (h : Planar d f) (hd : 0<d) : Homogeneous (ambient ℂ) d f :=
  ⟨hd,fun t _ z => h.scale t z⟩

theorem evaluate_vertical (d : ℕ) (p : ℂ[X]) : evaluate d p Complex.I=p.coeff d := by
  rw [evaluate,Finset.sum_eq_single_of_mem d (Finset.mem_range.mpr (Nat.lt_succ_self _))]
  · simp
  intro j hj hn
  have hl := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  simp [zero_pow (show d-j≠0 by omega)]

theorem evaluate_horizontal (hp : p.natDegree≤d) (x : ℝ) :
    evaluate d p (1+x*Complex.I)=p.eval (x:ℂ) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  simp [evaluate]

theorem evaluate_chart (hp : p.natDegree≤d) {z : ℂ} (hz : z.re≠0) :
    evaluate d p z=(z.re:ℂ)^d*p.eval ((z.im/z.re:ℝ):ℂ) := by
  have hh : z.re • ((1:ℂ)+(↑(z.im/z.re:ℝ))*Complex.I)=z := by
    apply Complex.ext <;> simp [Complex.real_smul,mul_div_cancel₀ _ hz]
  conv_lhs => rhs;rw [←hh]
  rw [evaluate_scale,evaluate_horizontal hp,Complex.real_smul,Complex.ofReal_pow]

end
end StructureCompetition.Angular
