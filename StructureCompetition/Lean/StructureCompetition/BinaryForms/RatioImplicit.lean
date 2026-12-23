module

public import StructureCompetition.BinaryForms.RatioDerivative

/-! A differentiable and locally unique solution near each simple ratio, including simple points on the circle. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {H : ℂ[X]} {q t : ℂ} {B : ℂ → ℂ}

structure LocalRatio (d : ℕ) (H : ℂ[X]) (q t : ℂ) (B : ℂ → ℂ) : Prop where
  value : B q=t
  diff : DifferentiableAt ℂ B q
  root : ∀ᶠ w in 𝓝 q, ratioEquation d H w (B w)=0
  unique : ∀ᶠ p : ℂ × ℂ in 𝓝 (q,t), ratioEquation d H p.1 p.2=0 → B p.1=p.2

theorem local_ratio (hd : 0<d) (he : ratioEquation d H q t=0)
    (hn : (diskCritical d H).eval (q*t)≠0) :
    ∃ B, LocalRatio d H q t B := by
  let f (p : ℂ × ℂ) := ratioEquation d H p.1 p.2
  have hc : ContDiffAt ℂ 1 f (q,t) := (ratio_smooth d H).contDiffAt
  have hf := hc.hasStrictFDerivAt (hc.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  obtain ⟨c,hn',hg⟩ := ratio_partial hd he hn
  have hi : ((fderiv ℂ f (q,t)).comp (ContinuousLinearMap.inr ℂ ℂ ℂ)).IsInvertible := by
    have hh := hf.hasFDerivAt.comp t (hasFDerivAt_prodMk_right (𝕜 := ℂ) q t)
    rw [hh.unique hg.hasFDerivAt]
    exact span_invertible hn'
  have he' : f (q,t)=0 := he
  have hu := hf.eventually_apply_eq_iff_implicitFunctionOfProdDomain hi
  refine ⟨hf.implicitFunctionOfProdDomain hi,hu.self_of_nhds.mp rfl,
    (hf.hasStrictFDerivAt_implicitFunctionOfProdDomain hi).differentiableAt,?_,?_⟩
  · exact (hf.eventually_apply_implicitFunctionOfProdDomain hi).mono
      (fun _ hx => hx.trans he')
  exact hu.mono (fun _ hx hy => hx.mp (hy.trans he'.symm))

theorem LocalRatio.matches (h : LocalRatio d H q t B) {ι : Type*} {l : Filter ι}
    {w u : ι → ℂ} (hw : Tendsto w l (𝓝 q)) (hu : Tendsto u l (𝓝 t))
    (he : ∀ᶠ i in l, ratioEquation d H (w i) (u i)=0) :
    ∀ᶠ i in l, B (w i)=u i := by
  filter_upwards [(hw.prodMk_nhds hu).eventually h.unique,he] with i hi hh
  exact hi hh

end
end StructureCompetition.BinaryForms
