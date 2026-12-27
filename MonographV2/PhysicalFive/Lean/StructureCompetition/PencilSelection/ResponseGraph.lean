module

public import StructureCompetition.PencilSelection.GraphNorm

/-!
# The full rational response has a semialgebraic graph

PAIR-OBSTRUCTION.md §5. A single guarded example witnesses the
validity of the rational expression. The graph statements themselves
apply to every input, allowing inverses at zero in the ambient map.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open RealProjection

def genuineRaw : RawPencil where
  P := genuinePrefix
  F := genuineF
  G := genuineG
  standard := genuine_standard
  first := genuine_square.1
  second := genuine_square.2
  guards := genuine_guards
  a := 1
  b := 1
  t := 0
  ha := one_ne_zero
  hb := one_ne_zero

variable {E F : Type*} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F]

theorem smap_finite {ι : Type*} [Finite ι] {f : E → ι → F}
    (h : ∀ i, SMap (fun x => f x i)) : SMap f := by
  have hh (i : ι) : Semi (fun z : E × (ι → F) => f z.1 i = z.2 i) :=
    (h i).test (U := E × (ι → F)) PMap.fst ((PMap.proj i).comp PMap.snd)
  exact (Semi.all_finite (p := fun i (z : E × (ι → F)) => f z.1 i = z.2 i) hh).congr
    (fun _ => funext_iff.symm)

theorem smap_response : SMap response := by
  have hp := genuineRaw.guarded.2.1
  exact hp.product_rule.graph.pair (smap_finite (f := fun y (i : Fin 65) =>
    coefficients (trialRetraction (upper y) (lower y) (X^i.val)))
      (fun i => (hp.retraction_rule (X^i.val)).graph))

theorem semi_response_norm :
    Semi (fun z : Response × ℝ => ‖z.1‖ ≤ z.2) := by
  have hc : SMap (fun z : Response × ℝ => z.2) := smap_poly PMap.snd.scalar
  have h₁ : Semi (fun z : Response × ℝ => ‖z.1.1‖ ≤ z.2) :=
    (smap_ambient_norm.preimage (U := Response × ℝ) (PMap.fst.comp PMap.fst)).le hc
  have h₂ (i : Fin 65) : Semi (fun z : Response × ℝ => ‖z.1.2 i‖ ≤ z.2) :=
    (smap_ambient_norm.preimage (U := Response × ℝ)
      ((PMap.proj i).comp (PMap.snd.comp PMap.fst))).le hc
  refine (h₁.and (Semi.all_finite (p := fun i (z : Response × ℝ) => ‖z.1.2 i‖ ≤ z.2) h₂)).congr ?_
  intro z
  rw [Prod.norm_def,max_le_iff]
  constructor
  · rintro ⟨ha,hb⟩
    exact ⟨ha,(pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans ha)).mpr hb⟩
  rintro ⟨ha,hb⟩
  exact ⟨ha,fun i => (norm_le_pi_norm z.1.2 i).trans hb⟩

theorem SMap.norm_response_le {r : E → Response} {u : E → ℝ} (hr : SMap r) (hu : SMap u) :
    Semi (fun x => ‖r x‖ ≤ u x) := (hr.pair hu).pull semi_response_norm

end
end StructureCompetition.PencilSelection
