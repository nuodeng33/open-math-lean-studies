module

public import StructureCompetition.PencilSelection.ParameterCover

/-!
# The exact image of the active parameter domain

PAIR-OBSTRUCTION.md §6. Translate and scale the raw weak
representative only after testing the centered normalized pair.
Both directions use precisely the original terminal readout.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {x : Parameters44} {v : Ambient}

theorem Active44.exact (h : Active44 x) : ExactMarks (parameterPrefix x) (parameterF x) (parameterG x) :=
  exact_of_separated (parameters_polar h.1).marked.1 (parameters_polar h.1).marked.2

theorem Active44.output (h : Active44 x) : coefficients (parameterOutput x) ∈ guardedImage :=
  h.exact.guarded_image h.2.2.1 (h.exact.guards h.2.2.2)
    (oldSlots_mem (parameterPrefix x) (x 37) (x 38) (x 39) (x 40) (x 41) (x 42)) h.2.1 (x 44)

theorem Active44.degree (h : Active44 x) : (parameterBase x).natDegree = 44 :=
  h.exact.standard.product_degree h.2.1 (bounded_V (parameterPrefix x) _
    (oldSlots_mem (parameterPrefix x) (x 37) (x 38) (x 39) (x 40) (x 41) (x 42)))

theorem active_iff : v ∈ guardedImage ↔
    ∃ x : Parameters44, Active44 x ∧ coefficients (parameterOutput x) = v := by
  constructor
  · rintro ⟨Q,h,z,hz,rfl⟩
    obtain ⟨w,hw,rfl⟩ := Submodule.mem_map.mp hz
    obtain ⟨x,hp,ht,hf,hg,hw',ha,hs⟩ := parameter_cover
      (polar_pair_iff.mpr ⟨Q.standard,h.2⟩) hw (Q.a*Q.b) Q.t
    refine ⟨x,⟨ht,ha.trans_ne (mul_ne_zero Q.ha Q.hb),?_,?_⟩,?_⟩
    · rw [hp]; exact h.1
    · rw [parameterPair,hf,hg]
      exact h.exact.usable Q.guards
    rw [parameterOutput,parameterBase,ha,hs,hf,hg,hw',Q.translated]
  rintro ⟨x,h,rfl⟩
  exact h.output

end
end StructureCompetition.PencilSelection
