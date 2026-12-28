module

public import StructureCompetition.SevenMarks.AnalyticProgram
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! SEVEN-MARK-MAX §3. Every full pair admits a real analytic local section through its actual program. -/
@[expose] public section
namespace StructureCompetition.SevenMarks
open Polynomial Filter Topology
open StructureCompetition.PencilSelection
open StructureCompetition.SignedGluing
open scoped Polynomial
noncomputable section
open scoped ContDiff

variable {d : Data} {m n : Marking}

theorem inverse43 {f : Source → Target} {x : Source} {L : Source →L[ℝ] Target}
    (ha : AnalyticAt ℝ f x) (der : HasFDerivAt f L x)
    (inj : Function.Injective L) :
    ∃ g : Target → Source, g (f x) = x ∧
      ∀ᶠ y in 𝓝 (f x), AnalyticAt ℝ g y ∧ f (g y) = y := by
  have dim := source_dim.trans target_dim.symm
  have hi : Function.Injective L.toLinearMap := inj
  have hb : Function.Bijective L.toLinearMap :=
    ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp hi⟩
  let e := (LinearEquiv.ofBijective _ hb).toContinuousLinearEquiv
  have he : fderiv ℝ f x = (e : Source →L[ℝ] Target) := der.fderiv
  have hf := ha.hasStrictFDerivAt
  rw [he] at hf
  let H := hf.toOpenPartialHomeomorph f
  have hg : AnalyticAt ℝ H.symm (f x) :=
    H.analyticAt_symm' hf.mem_toOpenPartialHomeomorph_source ha he
  exact ⟨H.symm,hf.localInverse_apply_image,
    hg.eventually_analyticAt.and hf.eventually_right_inverse⟩

def Data.validChart (d : Data) (b c : Bool) (u : Source) :=
  separation b c u.2.1 u.2.2 ≠ 0 ∧ (d.move u.1).P.h ≠ 0

theorem Data.chart_open (d : Data) (b c : Bool) :
    IsOpen {u | d.validChart b c u} := by
  have sep : Continuous (fun u : Source => separation b c u.2.1 u.2.2) :=
    continuous_iff_continuousAt.mpr fun u => (smooth_separation u b c).continuousAt
  have pivot : Continuous (fun u : Source => (d.move u.1).P.h) := by
    simp only [Data.move,perturb,Prefix.h,Prefix.u,Prefix.v]
    fun_prop
  exact (isOpen_ne_fun sep continuous_const).inter (isOpen_ne_fun pivot continuous_const)

def Data.realSection (d : Data) (m n : Marking) (g : Target → Source) (y : Target) :=
  AnalyticAt ℝ g y ∧ d.validChart (side m) (side n) (g y) ∧
    d.programMap (side m) (side n) (g y) = y ∧
    ∃ S, Program initial 7 S ∧ (d.evaluateChart (side m) (side n) (g y)).Y ∈ S

theorem Data.full.localSection (h : d.full m n) (hh : d.P.h ≠ 0) :
    ∃ g : Target → Source, g d.ordinary = centerPoint m n ∧
      ∀ᶠ y in 𝓝 d.ordinary, d.realSection m n g y := by
  have ok : d.validChart (side m) (side n) (centerPoint m n) :=
    ⟨separate_centers h.2.2.1,by simpa only [centerPoint,move_zero] using hh⟩
  obtain ⟨L,der,inj⟩ := h.2.2.2
  obtain ⟨g,eq,hg⟩ := inverse43 (d.analytic _ _ _ ok.1) der inj
  rw [(h.output hh).1] at eq hg
  have ne : ∀ᶠ y in 𝓝 d.ordinary, d.validChart (side m) (side n) (g y) :=
    hg.self_of_nhds.1.continuousAt.eventually
      ((d.chart_open _ _).eventually_mem (by rwa [eq]))
  refine ⟨g,eq,?_⟩
  filter_upwards [hg,ne] with y hy hv
  exact ⟨hy.1,hv,hy.2,d.chart_real _ _ _ hv.1 hv.2⟩

end
end StructureCompetition.SevenMarks
