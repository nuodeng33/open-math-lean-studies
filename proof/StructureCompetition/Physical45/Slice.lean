module

public import StructureCompetition.Physical45.CommonChart

/-! NIL-PHYSICAL-44. The transition parameter derivative and the marked inverse criterion refer to the same 39 variables. -/
@[expose] public section
namespace StructureCompetition.Physical45
open Polynomial IsolatedGaps Transition45 Marks45 Set Topology Filter
open scoped Polynomial
noncomputable section

open scoped ContDiff

theorem regular_iff_slice {f : ℝ × Normal → Slots} {p : ℝ} {x : Normal}
    (hf : DifferentiableAt ℝ f (p,x)) :
    Transition45.Regular f (p,x) ↔ Marks45.Regular (fun a => f (p,a)) x := by
  let g := fun a : Normal => (p,a)
  have hg : HasFDerivAt g (ContinuousLinearMap.inr ℝ ℝ Normal) x :=
    (hasFDerivAt_const p x).prodMk (hasFDerivAt_id x)
  have h := hf.hasFDerivAt.comp x hg
  constructor
  · rintro ⟨L,hL⟩
    exact ⟨L,by rw [hL];exact h⟩
  rintro ⟨L,hL⟩
  exact ⟨L,hL.unique h⟩

theorem ordered_regular (f : Chart → Slots) {x : Normal} :
    Marks45.Regular (f ∘ arrange) x ↔ Marks45.Regular f (arrange x) := by
  let e := ordering.toContinuousLinearEquiv
  constructor
  · rintro ⟨L,hL⟩
    have hh : (f ∘ arrange) ∘ e.symm = f := funext fun y => congrArg f (e.apply_symm_apply y)
    have h' : HasFDerivAt (f ∘ arrange) L.toContinuousLinearMap (e.symm (e x)) := by
      rw [e.symm_apply_apply];exact hL
    have hd := h'.comp (e x) e.symm.hasFDerivAt
    exact ⟨e.symm.trans L,by rw [←hh];exact hd⟩
  rintro ⟨L,hL⟩
  exact ⟨e.trans L,hL.comp x e.hasFDerivAt⟩

theorem along_chart {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × Chart → E) (hf : ContDiff ℝ ω f) :
    ContDiff ℝ ω (fun x : ℝ × Normal => f (x.1,chart x.2)) :=
  hf.comp (contDiff_fst.prodMk (chart_smooth.comp contDiff_snd))

namespace Center

variable (y : Center)

theorem path_smooth : ContDiff ℝ ω (y.physicalMap chart) :=
  along_chart _ (model_path y.a y.b y.c)

theorem pattern_smooth : ContDiff ℝ ω (y.physicalShape chart) :=
  along_chart _ (shape_path y.a y.b y.c)

end Center

end
end StructureCompetition.Physical45
