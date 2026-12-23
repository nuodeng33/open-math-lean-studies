module

public import StructureCompetition.Angular.Surjectivity
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-! An onto angular lift is nonconstant and has only finitely many critical points on each compact interval. -/

@[expose] public section

namespace StructureCompetition.Angular
open Filter Topology Set
noncomputable section

open Real

variable {d : ℕ} {f : ℂ → ℂ} {φ : ℝ → ℝ} {ν : ℤ} {t s : ℝ}

structure MapData (d : ℕ) (f : ℂ → ℂ) (φ : ℝ → ℝ) (ν : ℤ) : Prop extends Lift f φ ν where
  form : Planar d f
  degree : 0<d
  onto : Function.Surjective f

theorem Planar.map_data (h : Planar d f) (hd : 0<d) (hp : IsProperMap f)
    (hs : Function.Surjective f) : ∃ φ ν, MapData d f φ ν := by
  obtain ⟨φ,p,q,_,hl⟩ := h.lift ((h.proper_iff hd).mp hp)
  exact ⟨φ,_,hl,h,hd,hs⟩

theorem MapData.varies (h : MapData d f φ ν) : ∃ u v, φ u≠φ v := by
  have hs := (h.surjective_iff h.form h.degree).mp h.onto
  obtain ⟨_,⟨u,rfl⟩,hu⟩ := hs 0
  obtain ⟨_,⟨v,rfl⟩,hv⟩ := hs π
  refine ⟨u,v,fun he => ?_⟩
  rw [he,hv,ray_pi,ray_zero] at hu
  norm_num at hu

theorem MapData.level_isolated (h : MapData d f φ ν) (t a : ℝ) :
    ∀ᶠ s in 𝓝[≠] t, φ s≠a := by
  have ha : AnalyticOnNhd ℝ φ univ := fun x _ => h.analytic x
  have hh := ha.eqOn_or_eventually_ne_of_preconnected (analyticOnNhd_const (v := a))
    isPreconnected_univ
  rcases hh with he|he
  · obtain ⟨u,v,hv⟩ := h.varies
    exact (hv ((he (mem_univ u)).trans (he (mem_univ v)).symm)).elim
  exact eventually_codiscrete_iff_forall_eventually_nhdsNE.mp he t

theorem MapData.deriv_isolated (h : MapData d f φ ν) :
    ∀ᶠ t in codiscrete ℝ, deriv φ t≠0 := by
  have ha : AnalyticOnNhd ℝ φ univ := fun x _ => h.analytic x
  refine (ha.deriv.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ).resolve_left ?_
  intro he
  obtain ⟨u,v,hv⟩ := h.varies
  exact hv (is_const_of_deriv_eq_zero (fun t => (h.analytic t).differentiableAt)
    (fun t => he (mem_univ t)) _ _)

theorem MapData.finite_critical (h : MapData d f φ ν) (a b : ℝ) :
    {t∈Icc a b | deriv φ t=0}.Finite := by
  have hh := isCompact_Icc.finite_sdiff_of_mem_codiscreteWithin
    (h.deriv_isolated.filter_mono (codiscreteWithin_mono (subset_univ (Icc a b))))
  exact hh.subset (fun t ht => ⟨ht.1,fun hn => hn ht.2⟩)

end
end StructureCompetition.Angular
