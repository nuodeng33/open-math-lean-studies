module

public import RankCompetition.TR05.JetTruncate

/-!
The shifted coefficients depend differentiably on the scale and on the original paths.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open Polynomial

variable {K : Type} [DecidableEq K] [Fintype K] {q : ℕ}

omit [DecidableEq K] [Fintype K] in
theorem shift_input (x : Fin q → K → ℝ) (k : K) (v s : ℝ) :
    shifted v s (input x k) =
      ∑ j, C (x j k * s^j.val) * (X+C v)^j.val := by
  simp only [shifted,input,package,Polynomial.sum_comp,mul_comp,C_comp,X_pow_comp,mul_pow,← map_pow,
    map_sum,taylor_mul,taylor_pow,taylor_C,taylor_X,map_mul,mul_assoc]

omit [Fintype K] in
theorem move_entry (e : K) (a : ℕ) (M : ℝ[X]) (v t s : ℝ)
    (x : Fin q → K → ℝ) (j : Fin a) (k : K) :
    moveData e a M v t s x j k =
      (if k = e then t else 1) * ∑ l,
        (x l k * s^l.val) *
          (((if k = e then M else 1) * (X+C v)^l.val).coeff j.val) := by
  unfold moveData readPoly radial
  by_cases h : k = e
  · simp only [h,ite_true,shift_input,mul_assoc,coeff_C_mul]
    rw [mul_sum]
    congr 1
    rw [← lcoeff_apply,map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_left_comm M, lcoeff_apply,coeff_C_mul,mul_assoc]
  simp only [h,ite_false,shift_input,one_mul]
  rw [← lcoeff_apply,map_sum]
  simp only [lcoeff_apply,coeff_C_mul]

theorem move_differentiable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (e : K) (a : ℕ) (M : ℝ[X]) (v : ℝ) {t s : W → ℝ} {x : W → Fin q → K → ℝ} {w : W}
    (ht : DifferentiableAt ℝ t w) (hs : DifferentiableAt ℝ s w)
    (hx : DifferentiableAt ℝ x w) :
    DifferentiableAt ℝ (fun u => moveData e a M v (t u) (s u) (x u)) w := by
  apply differentiableAt_pi.mpr
  intro j
  apply differentiableAt_pi.mpr
  intro k
  simp only [move_entry]
  have hg : DifferentiableAt ℝ (fun u => if k = e then t u else (1:ℝ)) w := by
    split_ifs <;> fun_prop
  refine hg.mul (DifferentiableAt.fun_sum fun i _ => ?_)
  have hl := differentiableAt_pi.mp (differentiableAt_pi.mp hx i) k
  exact (hl.mul (hs.pow _)).mul_const _

end RankCompetition.TR05.Jet
