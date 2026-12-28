module

public import StructureCompetition.PencilSelection.PolarChart

/-!
# Inverting the polar chart on four prescribed offsets

CUBIC-LINE.md (2). Interpolate opposite products first and then
form half sums and differences of the two operands. The row of
degree eight fixes the normalization of the slope.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def midpointPoly (u v : ℝ[X]) := C (2:ℝ)⁻¹*(u+v)
def secantPoly (u v : ℝ[X]) (t : ℝ) := C (2*t)⁻¹*(u-v)

variable {P : Prefix} {u v w z : ℝ[X]} {t : ℝ}

theorem midpoint_slot (hu : u ∈ slots P) (hv : v ∈ slots P) :
    midpointPoly u v ∈ slots P :=
  mul_C_mem _ ((slots P).add_mem hu hv)

theorem secant_slot (hu : u ∈ slots P) (hv : v ∈ slots P) (t : ℝ) :
    secantPoly u v t ∈ slots P :=
  mul_C_mem _ ((slots P).sub_mem hu hv)

theorem midpoint_both (u v : ℝ[X]) :
    midpointPoly u v + midpointPoly u (-v) = u ∧
    midpointPoly u v + -midpointPoly u (-v) = v := by
  have he : C (2:ℝ)⁻¹+C (2:ℝ)⁻¹ = (1 : ℝ[X]) := by rw [← map_add];norm_num
  unfold midpointPoly
  constructor
  · linear_combination u*he
  linear_combination v*he

theorem secant_both (u v : ℝ[X]) (ht : t ≠ 0) :
    midpointPoly u v+C t*secantPoly u v t = u ∧
    midpointPoly u v+C (-t)*secantPoly u v t = v := by
  have h : C t*C (2*t)⁻¹ = (C (2:ℝ)⁻¹ : ℝ[X]) := by
    rw [← map_mul]
    congr 1
    field_simp
  unfold secantPoly
  rw [← mul_assoc,h,map_neg,neg_mul,← mul_assoc,h]
  have he : C (2:ℝ)⁻¹+C (2:ℝ)⁻¹ = (1 : ℝ[X]) := by rw [← map_add];norm_num
  unfold midpointPoly
  constructor
  · linear_combination u*he
  linear_combination v*he

theorem secant_unit (ht : 0 < t) (he : u.coeff 8+v.coeff 8-(w.coeff 8+z.coeff 8)=4*t) :
    (midpointPoly (secantPoly u w t) (secantPoly v z t)).coeff 8 = 1 := by
  simp only [midpointPoly,secantPoly,coeff_C_mul,coeff_add,coeff_sub]
  field_simp
  linarith only [he]

theorem polar_split (hu : u ∈ slots P) (hv : v ∈ slots P) (hw : w ∈ slots P)
    (hz : z ∈ slots P) (ht : 0 < t)
    (he : u.coeff 8+v.coeff 8-(w.coeff 8+z.coeff 8)=4*t) :
    ∃ m N R K, PolarFrame P m N R K t ∧
      polarProduct P m N R K t = (P.T+u)*(P.T+v) ∧
      polarProduct P m N R K (-t) = (P.T+w)*(P.T+z) := by
  have ha := midpoint_slot hu hw
  have hb := midpoint_slot hv hz
  have hc := secant_slot hu hw t
  have hd := secant_slot hv hz t
  refine ⟨_,_,_,_,⟨midpoint_slot ha hb,midpoint_slot ha ((slots P).neg_mem hb),
    midpoint_slot hc hd,secant_unit ht he,midpoint_slot hc ((slots P).neg_mem hd),ht⟩,?_⟩
  obtain ⟨a,b⟩ := midpoint_both (midpointPoly u w) (midpointPoly v z)
  obtain ⟨c,d⟩ := midpoint_both (secantPoly u w t) (secantPoly v z t)
  obtain ⟨h₁,h₂⟩ := secant_both u w ht.ne'
  obtain ⟨h₃,h₄⟩ := secant_both v z ht.ne'
  simp only [polarProduct,polarOperand,a,b,c,d,h₁,h₂,h₃,h₄,and_self]

end
end StructureCompetition.PencilSelection
