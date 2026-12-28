module

public import StructureCompetition.SignedGluing.ChangedCost

/-!
# A dense family of zero-loss witnesses

SIGNED-GLUING.md §4. Genuine marked pairs have a common sign in
the actual test, including both choices at zero residue. A nonzero
output scale can always be absorbed back into the terminal old vector.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def Witness.exactTests (d : Witness) :=
  mark d.P d.F d.G d.s ∧ mark d.P d.F d.G d.t

variable {d : Witness}

theorem exact_zero (h : d.exactTests) : epsilon d.family = 0 := by
  have ht : ∀ i, overPrefix d.P (d.family i) := by
    rintro (_|_)
    · exact ⟨_,_,h.1,by simp,rfl⟩
    exact ⟨_,_,h.2,by simp,rfl⟩
  have hm : d.family ∈ commonImage (fun _ => True) Bool := ⟨d.P,trivial,ht⟩
  have hc := Metric.infDist_zero_of_mem hm
  exact (common_zero d.test (R:=fun _ => True) (fun _ _ => trivial)).mp hc

theorem exact_free (h : d.exactTests) (a t : ℝ) : d.penalty a t = 0 := by
  rw [Witness.penalty,Witness.loss,exact_zero h,rate_zero,mul_zero]

theorem guarded_free {x : Ambient} (hx : x ∈ guardedImage) :
    ∃ (d : Witness) (a t : ℝ), a ≠ 0 ∧ d.exactTests ∧
      x = coefficients (changeOutput a t d.output) := by
  obtain ⟨Q,h,z,hz,rfl⟩ := hx
  obtain ⟨w,hw,rfl⟩ := Submodule.mem_map.mp hz
  obtain ⟨s,t,hn,_,hs,ht⟩ := h.2
  let a := Q.a*Q.b
  have ha : a ≠ 0 := mul_ne_zero Q.ha Q.hb
  let d : Witness := ⟨Q.P,Q.F,Q.G,C a⁻¹*w,s,t,Q.standard,Q.first,Q.second,
    mul_C_mem _ hw,h.1,hn⟩
  refine ⟨d,a,Q.t,ha,⟨hs,ht⟩,?_⟩
  rw [Q.translated]
  change coefficients (taylor Q.t (C a*(Q.F*Q.G)+w)) =
    coefficients (taylor Q.t (C a*(Q.F*Q.G+C a⁻¹*w)))
  rw [mul_add,← mul_assoc (C a) (C a⁻¹),← map_mul,mul_inv_cancel₀ ha,map_one,one_mul]

end
end StructureCompetition.SignedGluing
