module

public import StructureCompetition.SevenMarks.RationalPaths

/-!
# Both real branches in the axial identity case

SEVEN-MARK-BOUND-CHECK.md §2. At a positive first row, a zero B
annihilates the B-column. When B is nonzero the two branches have
independent signs once the top entry has been oriented.
-/

@[expose] public section
namespace StructureCompetition.SevenMarks
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open StructureCompetition.SignedGluing
open scoped Polynomial
noncomputable section

def branch (s : Axes) (r : Six) (k : ℝ) : Quad :=
  ⟨√(r 0),k*√(axial s r),0,0⟩

variable {y : Curve} {t k : ℝ} {z : Quad}

theorem branch_square (s : Axes) (r : Six) (hk : k^2 = 1) :
    Q s (branch s r k) = Q s ⟨√(r 0),√(axial s r),0,0⟩ := by
  rw [six_Q,six_Q]
  simp [branch,mul_pow,hk]

theorem Curve.axial_diff (y : Curve) (t : ℝ) :
    DifferentiableAt ℝ (fun x => axial y.axes (y.atRow x)) t :=
  ((y.variation t 5).differentiableAt.neg).div_const _

theorem Curve.axis_kernel (h : y.valid) (hi : y.identical)
    (hz : y.row 1 = 0 ∧ y.row 2 = 0) (hp : 0 < y.atRow t 0)
    (he : 0 < axial y.axes (y.atRow t)) (hk : k^2 = 1) :
    ¬ rigid y.axes (branch y.axes (y.atRow t) k) (y.velocity t) := by
  have ha := (y.variation t 0).differentiableAt.sqrt hp.ne'
  have hb := y.axial_diff t
  have hq : PathAt (fun x => branch y.axes (y.atRow x) k) t :=
    ⟨ha,(hb.sqrt he.ne').const_mul _,differentiableAt_const _,differentiableAt_const _⟩
  apply Curve.not_rigid hq
  filter_upwards [Curve.positive_near hp,hb.continuousAt.tendsto.eventually_const_lt he]
    with x h₁ h₂
  rw [branch_square _ _ hk]
  exact axial_square h.1 h₁ (by rw [← y.evaluate,hz.1,eval_zero])
    (by rw [← y.evaluate,hz.2,eval_zero]) (Curve.all_pass hi x).1
      (Curve.all_pass hi x).2.1 h₂.le

theorem Curve.axis_zero (h : y.valid) (hi : y.identical)
    (hv : y.row 1 = 0 ∧ y.row 2 = 0)
    (hz : y.atRow t = Q y.axes z) (ho : oriented z)
    (hr : rigid y.axes z (y.velocity t)) : y.atRow t 0 = 0 := by
  by_contra hn
  have hp : 0 < y.atRow t 0 :=
    lt_of_le_of_ne (by rw [(square_first hz).1];exact sq_nonneg _) (Ne.symm hn)
  obtain ⟨he,hc,hd⟩ := axial_needed h.1 hp (by rw [← y.evaluate,hv.1,eval_zero])
    (by rw [← y.evaluate,hv.2,eval_zero]) hz
  by_cases hb : z.b = 0
  · have ht : tangent y.axes z ⟨0,1,0,0⟩ = 0 := by
      funext i
      fin_cases i <;> simp [tangent,cross,rowsVector,polar,hb,hc,hd]
    have hq := hr.kernel ht
    simp [origin] at hq
  have ha : 0 < axial y.axes (y.atRow t) := by rw [he]; exact sq_pos_of_ne_zero hb
  obtain ⟨k,hk,hs⟩ : ∃ k : ℝ, k^2 = 1 ∧ k*√(axial y.axes (y.atRow t)) = z.b := by
    rw [he,Real.sqrt_sq_eq_abs]
    rcases le_total 0 z.b with hu|hu
    · exact ⟨1,by simp,by rw [abs_of_nonneg hu,one_mul]⟩
    exact ⟨-1,by norm_num,by rw [abs_of_nonpos hu];ring⟩
  have hu : branch y.axes (y.atRow t) k = z := by
    refine quad_equal ?_ hs hc.symm hd.symm
    simp [branch,(square_first hz).1,Real.sqrt_sq ho.nonnegative]
  apply Curve.axis_kernel h hi hv hp ha hk
  rwa [hu]

end
end StructureCompetition.SevenMarks
