module

public import StructureCompetition.Marks45.Box
public import StructureCompetition.Marks45.LocalDifferential

/-!
# Regularity in the box coordinates and the original 39 variables

NIL-PHYSICAL-44.md §3. The positive-gap domain maps bijectively to
the distinct-position domain. All twenty-six affine coordinates are
retained even when the shape entries of the actual table are counted.
-/

@[expose] public section
namespace StructureCompetition.Marks45
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

open scoped ContDiff

theorem gap_open : IsOpen {d : Chart | positiveGap d} :=
  isOpen_lt continuous_const (g:=fun d : Chart => d.2.2.2.2) (by fun_prop)

theorem box_regular {d : Chart} (h : positiveGap d) (s : TableEntries) :
    Regular (boxMap s) d ↔ Regular (model s) (decodeBox d) := by
  have h₁ : encodeBox ∘ decodeBox =ᶠ[𝓝 d] id :=
    (gap_open.eventually_mem h).mono fun _ hu => box_encode hu
  have h₂ : decodeBox ∘ encodeBox =ᶠ[𝓝 (decodeBox d)] id :=
    (distinct_open.eventually_mem (box_positive h)).mono fun _ hz => box_decode hz
  exact change_regular (decode_smooth.differentiable (by simp) d)
    ((encode_smooth (box_positive h)).differentiableAt (by simp)) h₁ h₂ (model s)

theorem box_compose {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : TableEntries → Chart → E) (hf : ContDiff ℝ ω (fun x : TableEntries × Chart => f x.1 x.2)) :
    ContDiff ℝ ω (fun x : TableEntries × Chart => f x.1 (decodeBox x.2)) :=
  hf.comp (contDiff_fst.prodMk (decode_smooth.comp contDiff_snd))

theorem box_smooth : ContDiff ℝ ω (fun x : TableEntries × Chart => boxMap x.1 x.2) :=
  box_compose model model_smooth

theorem box_shape_smooth :
    ContDiff ℝ ω (fun x : TableEntries × Chart => boxShape x.1 x.2) :=
  box_compose shape shape_smooth

theorem box_physical (a b c : ℝ) {τ : ℝ} (hτ : τ ≠ 0) (d : Chart) :
    boxMap (physicalTable a b c τ) d = Physical45.active a b c τ
      (output (Physical45.quartic a b c) (C τ*X) (decodeBox d)) :=
  model_physical a b c hτ (decodeBox d)

end
end StructureCompetition.Marks45
