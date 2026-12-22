module

public import StructureCompetition.PencilSelection.Alternating

/-!
# Analytic selections under a change of parameter

PENCIL-SELECTION.md §3. Preserve all six polynomial outputs
under local equality, composition and rescaling of homogeneous
coordinates.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open scoped ContDiff


variable {Z X : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup X] [NormedSpace ℝ X] {a : Z} {u : X → Z} {b : X}

theorem AnalyticRows.congr {f g : Z → ℝ[X]} (h : AnalyticRows g a)
    (he : f =ᶠ[𝓝 a] g) : AnalyticRows f a := by
  refine fun i => (h i).congr_of_eventuallyEq ?_
  filter_upwards [he] with z hz
  exact congrArg (fun q : ℝ[X] => q.coeff i) hz

theorem AnalyticSelection.congr {f g : Z → Selection} (h : AnalyticSelection g a)
    (he : f =ᶠ[𝓝 a] g) : AnalyticSelection f a := by
  refine ⟨h.x.congr_of_eventuallyEq ?_,h.y.congr_of_eventuallyEq ?_,h.d.congr ?_,h.e.congr ?_,
    ⟨h.p.left.congr ?_,h.p.right.congr ?_⟩,⟨h.q.left.congr ?_,h.q.right.congr ?_⟩⟩ <;>
    filter_upwards [he] with z hz <;> simp only [hz]

theorem AnalyticSelection.comp {g : Z → Selection} (h : AnalyticSelection g (u b))
    (hu : ContDiffAt ℝ ω u b) : AnalyticSelection (g ∘ u) b :=
  ⟨h.x.comp b hu,h.y.comp b hu,h.d.comp hu,h.e.comp hu,
    ⟨h.p.left.comp hu,h.p.right.comp hu⟩,⟨h.q.left.comp hu,h.q.right.comp hu⟩⟩

variable {P : Prefix} {F G : ℝ[X]} {R : ℝ} {s : Selection}

theorem SelectsAt.scale {v : Pair} (h : SelectsAt P F G R v s) (k : ℝ) :
    SelectsAt P F G R (k • v) s := by
  refine { h with keeps := ?_ }
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,map_mul,mul_assoc,← mul_add,h.keeps,mul_zero]

theorem SelectsAt.finite {x y : ℝ} (hx : x ≠ 0) (h : SelectsAt P F G R (1,y/x) s) :
    SelectsAt P F G R (x,y) s := by
  simpa only [Prod.smul_mk,smul_eq_mul,mul_one,mul_div_cancel₀ _ hx] using h.scale x

theorem SelectsAt.reciprocal {x y : ℝ} (hy : y ≠ 0) (h : SelectsAt P F G R (x/y,1) s) :
    SelectsAt P F G R (x,y) s := by
  simpa only [Prod.smul_mk,smul_eq_mul,mul_one,mul_div_cancel₀ _ hy] using h.scale y

def GoodNear (P : Prefix) (F G : ℝ[X]) (R : ℝ) (v : Z → Pair) (f : Z → Selection) (a : Z) :=
  ∀ᶠ z in 𝓝 a, SelectsAt P F G R (v z) (f z) ∧ AnalyticSelection f z

theorem GoodNear.congr {v : Z → Pair} {f g : Z → Selection}
    (h : GoodNear P F G R v g a) (he : f =ᶠ[𝓝 a] g) : GoodNear P F G R v f a := by
  filter_upwards [eventually_eventually_nhds.mpr he,h] with z hz hg
  exact ⟨hz.self_of_nhds.symm ▸ hg.1,hg.2.congr hz⟩

end
end StructureCompetition.PencilSelection
