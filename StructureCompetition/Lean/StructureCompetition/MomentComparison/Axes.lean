module

public import StructureCompetition.MomentComparison.ExactTransfer

/-! A source of zero error and the plane with just the two coordinate axes. -/
@[expose] public section
namespace StructureCompetition.MomentComparison
open Filter Topology Metric RealProjection
open scoped RealInnerProductSpace
noncomputable section

namespace DefectExample

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def pair (a b : ℝ) : Plane := WithLp.toLp 2 ![a,b]

def line : Cone ℝ where
  carrier := Set.univ
  closed := isClosed_univ
  smul := by simp
  spans := Submodule.span_univ

lemma line_error : line.error = 0 := by
  obtain ⟨p,_,hp⟩ := line.worst
  exact hp.symm.trans (Metric.infDist_zero_of_mem (Set.mem_univ _))

def axes : Cone Plane where
  carrier := {x | x 0 = 0 ∨ x 1 = 0}
  closed := (isClosed_eq (show Continuous (fun x : Plane => x 0) by fun_prop) continuous_const).union
    (isClosed_eq (show Continuous (fun x : Plane => x 1) by fun_prop) continuous_const)
  smul := by
    rintro a x (h|h)
    · left; simp [h]
    · right; simp [h]
  spans := by
    apply top_unique
    intro x _
    have he : x = pair (x 0) 0 + pair 0 (x 1) := by
      ext i
      fin_cases i <;> simp [pair]
    rw [he]
    exact Submodule.add_mem _ (Submodule.subset_span (Or.inr rfl))
      (Submodule.subset_span (Or.inl rfl))

lemma plane_sq (v : Plane) : ‖v‖^2 = (v 0)^2 + (v 1)^2 := by
  simp only [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Real.norm_eq_abs,sq_abs]

lemma plane_inner (x y : Plane) : ⟪x,y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply,Fin.sum_univ_two]
  simp [mul_comm]

lemma pair_norm {a b : ℝ} (h : a^2 + b^2 = 1) : ‖pair a b‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,plane_sq,one_pow]
  exact h

lemma axes_upper : axes.error^2 ≤ 1/2 := by
  obtain ⟨p,hp,hw⟩ := axes.worst
  have h0 := axes.distance_bound hp (u := pair 1 0) (Or.inr rfl) (pair_norm (by norm_num))
  have h1 := axes.distance_bound hp (u := pair 0 1) (Or.inl rfl) (pair_norm (by norm_num))
  have he := plane_sq p
  rw [hp] at he
  rw [plane_inner,hw] at h0 h1
  simp [pair] at h0 h1
  linarith

lemma diagonal_contact {r : ℝ} (h : r^2 = 1/2) {u : Plane}
    (hu : u ∈ axes.carrier) (hn : ‖u‖ = 1) : ⟪pair r r,u⟫^2 = 1/2 := by
  have he := plane_sq u
  rw [hn,one_pow] at he
  rw [plane_inner]
  change (r*u 0 + r*u 1)^2 = _
  change u 0 = 0 ∨ u 1 = 0 at hu
  rcases hu with hz|hz
  · rw [hz,zero_pow (by decide : 2 ≠ 0),zero_add] at he
    rw [hz,mul_zero,zero_add,mul_pow,h,← he,mul_one]
  rw [hz,zero_pow (by decide : 2 ≠ 0),add_zero] at he
  rw [hz,mul_zero,add_zero,mul_pow,h,← he,mul_one]

theorem axes_error : axes.error^2 = 1/2 := by
  let r := Real.sqrt (1/2)
  have h : r^2 = 1/2 := Real.sq_sqrt (by norm_num)
  have hp : ‖pair r r‖ = 1 := pair_norm (by linarith)
  obtain ⟨u,hu,hn,he⟩ := axes.nearest hp
  rw [diagonal_contact h hu hn] at he
  refine le_antisymm axes_upper ?_
  exact le_trans (by linarith : (1:ℝ)/2 ≤ axes.miss (pair r r)^2)
    (pow_le_pow_left₀ (axes.miss_nonneg _) (axes.miss_le hp) _)

end DefectExample

end

end StructureCompetition.MomentComparison
