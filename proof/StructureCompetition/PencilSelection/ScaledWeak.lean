module

public import StructureCompetition.PencilSelection.ScaledPrefix

/-!
# Restoring the weak pair after solving the normalized equations

ONE-DIRECTION.md §1. The two small polynomials in G have scaling
weights 12 and 20. The mark parameter has weight four, and the
old readouts of the two different stages have weights 24 and 44.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {P : Prefix} {F G w : ℝ[X]} {r : ℝ}

theorem scaled_weakLower (hr : r ≠ 0) (P : Prefix) (c : ℝ) (a b : ℝ[X]) :
    dilate r 20 (weakLower P c a b) =
      weakLower (scaledPrefix r P) (r^4*c) (dilate r 12 a) (dilate r 20 b) := by
  rw [weakLower,weakLower,dilate_add,show 20 = 12+8 from rfl,dilate_mul,
    dilate_add,dilate_add,dilate_offset (by decide : 8 ≤ 12),
    scaled_twelve hr,scaled_octic hr]

theorem scaled_weakUpper (hr : r ≠ 0) (P : Prefix) (u v G : ℝ[X]) (s : ℝ) (w : ℝ[X]) :
    dilate r 24 (weakUpper P u v G s w) =
      weakUpper (scaledPrefix r P) (dilate r 12 u) (dilate r 12 v)
        (dilate r 20 G) (r^4*s) (dilate r 24 w) := by
  rw [weakUpper,weakUpper,dilate_add,dilate_add,dilate_offset (by decide : 20 ≤ 24),
    show 24=12+12 from rfl,dilate_mul,dilate_add,dilate_add,scaled_twelve hr]

theorem WeakRecipe.scale (h : WeakRecipe P F G) (hr : r ≠ 0) :
    WeakRecipe (scaledPrefix r P) (dilate r 24 F) (dilate r 20 G) := by
  constructor
  · rw [scaled_residue]
    exact mul_ne_zero (pow_ne_zero _ hr) h.residue
  · obtain ⟨c,a,b,ha,hb,rfl⟩ := h.lower
    exact ⟨_,_,_,(dilate_degree hr 12 a).trans_le ha,(dilate_degree hr 20 b).trans_le hb,
      scaled_weakLower hr P c a b⟩
  obtain ⟨u,hu,v,hv,h₁,h₂,s,w,hw,rfl⟩ := h.upper
  exact ⟨_,scaled_U hr P (by decide : 8 ≤ 12) _ hu,
    _,scaled_U hr P (by decide : 8 ≤ 12) _ hv,
    by rw [dilate_coeff_raw,h₁,zero_mul,mul_zero],
    by rw [dilate_coeff_raw,h₂,zero_mul,mul_zero],
    _,_,scaled_V hr P (by decide : 12 ≤ 24) _ hw,scaled_weakUpper hr P u v G s w⟩

theorem centered44.scale (h : centered44 F) (r : ℝ) : centered44 (F.scaleRoots r) := by
  refine ⟨?_,(natDegree_scaleRoots ..).trans h.2.1,by rw [coeff_scaleRoots,h.2.2,zero_mul]⟩
  rw [Monic,← coeff_natDegree,natDegree_scaleRoots,coeff_scaleRoots,
    h.1.coeff_natDegree,Nat.sub_self,pow_zero,mul_one]

theorem centered44.restore (h : centered44 F) (hr : r ≠ 0) :
    dilate r⁻¹ 44 (F.scaleRoots r) = F := by
  rw [dilate_roots (inv_ne_zero hr) (h.scale r).2.1,← scaleRoots_mul,
    mul_inv_cancel₀ hr,scaleRoots_one]

end
end StructureCompetition.PencilSelection
