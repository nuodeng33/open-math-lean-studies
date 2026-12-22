module

public import StructureCompetition.MomentComparison.Rayleigh

/-! Use the nearest admissible direction to bound the bottom of a symmetric operator on the entire space. -/
@[expose] public section
namespace StructureCompetition.MomentComparison
open Filter Topology Metric
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {Q : Op E} {x u : E} {a b : ℝ}

/-- Positivity is required only on the specified cone. -/
def PositiveOn (K : Cone E) (Q : Op E) := ∀ x ∈ K.carrier, 0 ≤ quad Q x

def Upper (Q : Op E) (b : ℝ) := ∀ x, quad Q x ≤ b * ‖x‖^2

def Dual (K : Cone E) (Q : Op E) :=
  (Q : E →ₗ[ℝ] E).IsSymmetric ∧ PositiveOn K Q ∧ Upper Q 1

lemma Upper.of_norm (Q : Op E) : Upper Q ‖Q‖ :=
  fun x => (le_abs_self _).trans (quad_norm Q x)

def orthPart (x u : E) := u - ⟪x,u⟫ • x

theorem orthogonal (hx : ‖x‖ = 1) (u : E) : ⟪x,orthPart x u⟫ = 0 := by
  simp [orthPart,inner_sub_right,real_inner_smul_right,hx]

theorem part_norm (hx : ‖x‖ = 1) (hu : ‖u‖ = 1) :
    ‖orthPart x u‖^2 = 1-⟪x,u⟫^2 := by
  rw [orthPart,norm_sub_sq_real,real_inner_smul_right,real_inner_comm u x,
    norm_smul,hx,hu,Real.norm_eq_abs,mul_one,sq_abs]
  ring

theorem split_quad (hs : (Q : E →ₗ[ℝ] E).IsSymmetric) (hx : ‖x‖ = 1)
    (he : Q x = a • x) (u : E) :
    quad Q u = a*⟪x,u⟫^2 + quad Q (orthPart x u) := by
  have hz : ⟪Q x,orthPart x u⟫ = 0 := by
    rw [he,real_inner_smul_left,orthogonal hx,mul_zero]
  have hz' : ⟪Q (orthPart x u),x⟫ = 0 := by
    rw [show ⟪Q (orthPart x u),x⟫ = ⟪orthPart x u,Q x⟫ from hs _ _,real_inner_comm,hz]
  have h : ⟪x,u⟫ • x + orthPart x u = u := by simp [orthPart]
  conv_lhs => rw [← h]
  rw [quad,quad,map_add,map_smul,inner_add_left,real_inner_smul_left,
    inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,hz,hz',
    he,real_inner_smul_left,real_inner_self_eq_norm_sq,hx]
  ring

namespace Cone

variable {K : Cone E}

theorem point_bound (hs : (Q : E →ₗ[ℝ] E).IsSymmetric)
    (hpos : PositiveOn K Q) (hupper : Upper Q b)
    (hx : ‖x‖ = 1) (he : Q x = a • x) (hu : K.Near x u) :
    0 ≤ a*(1-K.miss x^2) + b*K.miss x^2 := by
  have h := hpos u hu.1
  rw [split_quad hs hx he] at h
  have hv := hupper (orthPart x u)
  rw [part_norm hx hu.2.1,show 1-⟪x,u⟫^2 = K.miss x^2 by linarith [hu.2.2]] at hv
  rw [show 1-K.miss x^2 = ⟪x,u⟫^2 by linarith [hu.2.2]]
  exact h.trans (add_le_add_right hv _)

variable [FiniteDimensional ℝ E]

theorem lower_bound [Nontrivial E] (hs : IsSelfAdjoint Q) (hpos : PositiveOn K Q)
    (hb : 0 ≤ b) (hupper : Upper Q b) : -(K.ratio*b) ≤ least Q := by
  obtain ⟨x,hx,he⟩ := least_attained Q
  obtain ⟨u,hu⟩ := K.nearest hx
  have hp := point_bound hs.isSymmetric hpos hupper hx (eigen_least hs hx he) hu
  by_cases hle : 0 ≤ least Q
  · exact (neg_nonpos.mpr (mul_nonneg K.ratio_nonneg hb)).trans hle
  have hsq := pow_le_pow_left₀ (K.miss_nonneg _) (K.miss_le hx) 2
  rw [neg_le,ratio,div_mul_eq_mul_div,le_div_iff₀ K.denominator_pos]
  nlinarith only [hp,mul_le_mul_of_nonneg_left hsq (show 0 ≤ b-least Q by linarith)]

theorem lower_quad (hs : IsSelfAdjoint Q) (hpos : PositiveOn K Q) (hb : 0 ≤ b)
    (hupper : Upper Q b) (x : E) : -(K.ratio*b)*‖x‖^2 ≤ quad Q x := by
  rcases subsingleton_or_nontrivial E with h|h
  · simp [Subsingleton.elim x 0,quad]
  exact (mul_le_mul_of_nonneg_right (lower_bound hs hpos hb hupper) (sq_nonneg _)).trans
    (spectral_bounds Q x).1

theorem pointwise [Nontrivial E] (hs : IsSelfAdjoint Q) (hpos : PositiveOn K Q) :
    -K.ratio * max 0 (greatest Q) ≤ least Q := by
  rw [neg_mul]
  exact lower_bound hs hpos (le_max_left _ _) (fun z => (spectral_bounds Q z).2.trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))

end Cone

end

end StructureCompetition.MomentComparison
