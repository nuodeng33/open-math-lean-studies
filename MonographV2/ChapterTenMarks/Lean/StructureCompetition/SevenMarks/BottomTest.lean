module

public import StructureCompetition.SevenMarks.ZeroArms

/-!
# The residual quadratic at zero first entry

SEVEN-MARK-BOUND-CHECK.md §1. Use ξ=B² as a root parameter. No
division by uv−2h is performed. Every positive B satisfying the
test gives exactly one oriented solution.
-/

@[expose] public section
namespace StructureCompetition.SevenMarks
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open StructureCompetition.SignedGluing
open scoped Polynomial
noncomputable section

def chi (s : Axes) (r : Six) : ℝ[X] :=
  C (s.1*s.2.1-2*s.2.2)*X^2+C (s.1*r 4+s.2.1*r 3-2*r 5)*X+C (r 3*r 4)

def rebuild (s : Axes) (r : Six) (b : ℝ) : Quad :=
  ⟨0,b,(r 3+s.1*b^2)/(2*b),(r 4+s.2.1*b^2)/(2*b)⟩

variable {s : Axes} {r : Six} {z : Quad} {b : ℝ}

theorem chi_degree (s : Axes) (r : Six) : (chi s r).natDegree ≤ 2 := by
  unfold chi
  compute_degree!

theorem chi_root (hz : r = Q s z) : (chi s r).IsRoot (z.b^2) := by
  obtain ⟨u,v,e⟩ := square_last hz
  simp only [IsRoot,chi,eval_add,eval_mul,eval_C,eval_pow,eval_X,u,v,e]
  ring

theorem recover_bottom (hz : r = Q s z) (ha : z.a = 0) (hb : 0 < z.b) :
    rebuild s r z.b = z := by
  obtain ⟨u,v,_⟩ := square_last hz
  refine quad_equal ha.symm rfl ?_ ?_
  · simp only [rebuild,u]
    field_simp
    ring
  simp only [rebuild,v]
  field_simp
  ring

theorem rebuild_square (hp : r 0 = 0) (ha : r 1 = 0) (hb : r 2 = 0) (hn : 0 < b)
    (hc : (chi s r).IsRoot (b^2)) : r = Q s (rebuild s r b) := by
  simp only [IsRoot,chi,eval_add,eval_mul,eval_C,eval_pow,eval_X] at hc
  rw [six_Q]
  funext i
  fin_cases i <;> simp [rebuild,hp,ha,hb] <;> field_simp <;> linarith only [hc]

theorem chi_coeffs (hc : chi s r = 0) :
    s.1*s.2.1 = 2*s.2.2 ∧ s.1*r 4+s.2.1*r 3 = 2*r 5 := by
  have h₂ := congrArg (fun p : ℝ[X] => p.coeff 2) hc
  have h₁ := congrArg (fun p : ℝ[X] => p.coeff 1) hc
  simp only [chi,coeff_add,coeff_C_mul,coeff_C,coeff_X,coeff_X_pow,coeff_zero] at h₂ h₁
  norm_num at h₂ h₁
  exact ⟨sub_eq_zero.mp h₂,sub_eq_zero.mp h₁⟩

end
end StructureCompetition.SevenMarks
