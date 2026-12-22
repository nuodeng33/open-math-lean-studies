module

public import StructureCompetition.BinaryForms.CubicLimit

/-! The cubic exception is precisely the orthogonal and scaling orbit of x³+y³, with all projective chart choices included. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P : ℝ[X]} {s t a b : ℝ}

theorem chart_preserves_orthogonal (ho : cos (s-t)=0) (c : ℝ) :
    cos (chart c s-chart c t)=0 := by
  have hh (x y : ℝ) : |cos (chart c x-y)|=|cos (x-y)| := by
    simpa only [axis_value,pow_one] using trace_chart 1 (axis 1 y) c x
  rw [←abs_eq_zero,hh,cosine_rev s,hh,cosine_rev t,ho,abs_zero]

theorem chart_axes (hd : 0<d) (ho : cos (s-t)=0) (ha : |a|=1) (hb : |b|=1) :
    DoubleAxis d (twoAxes d s t a b) := by
  let c := -(π/2)
  let P := twoAxes d s t a b
  have loc (x) : chart c x∈period := by rw [period_chart]; exact chart_mem c x
  have hv := axes_values hd ho a b
  refine ⟨_,loc s,_,loc t,chart_preserves_orthogonal ho c,
    traceForm d P (chart c s),traceForm d P (chart c t),?_,?_,?_⟩
  · rw [trace_chart,hv.1,ha]
  · rw [trace_chart,hv.2,hb]
  have he (x) := contact_power_shift d P c x 1
  simp only [one_mul] at he
  rw [twoAxes,twoAxes,he s,he t,hv.1,hv.2]

theorem unit_diagonal (hp : Form 3 P) (hu : spectral 3 P=1)
    (h : Related (traceForm 3 P) (traceForm 3 diagonalCubic)) : DoubleAxis 3 P := by
  obtain ⟨a,b,e,_,he,h⟩ := h
  have ha := scale_unit hu diagonal_pair.normal.2.1 he h
  let s := e*(0-b)
  let t := e*(π/2-b)
  have ho : cos (s-t)=0 := by
    rw [show s-t=e*(-(π/2)) by unfold s t;ring,signed_cos _ he,cos_neg,cos_pi_div_two]
  have eq : P=twoAxes 3 s t a a := by
    refine trace_ext hp (axes_form _ _ _ _ _) (fun x _ => ?_)
    have hx (y : ℝ) : cos (x-e*(y-b))=cos (e*x+b-y) := by
      rw [←signed_cos _ he]
      congr 1
      linarith only [inverse_angle he y b]
    rw [h,diagonal_axes,axes_trace,axes_trace]
    unfold s t
    rw [hx,hx,one_mul,one_mul,mul_add]
  rw [eq]
  exact chart_axes (by decide : 0<3) ho ha ha

theorem cubic_exception_iff (hp : Form d P) (hn : P≠0) :
    CubicException d P ↔ d=3 ∧ Related (traceForm d P) (traceForm 3 diagonalCubic) := by
  have hs := spectral_pos hp hn
  have hg : Related (traceForm d ((spectral d P)⁻¹ • P)) (traceForm d P) :=
    ⟨_,0,1,inv_ne_zero hs.ne',abs_one,fun x => by rw [trace_scale,one_mul,add_zero]⟩
  constructor
  · rintro ⟨rfl,h⟩
    exact ⟨rfl,hg.symm.trans h.model⟩
  rintro ⟨rfl,h⟩
  exact ⟨rfl,unit_diagonal (hp.scale _) (normalized_spectral hp hn) (hg.trans h)⟩

end
end StructureCompetition.BinaryForms
