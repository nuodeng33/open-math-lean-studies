module

public import RankCompetition.TR05.JetCorrectedImage

/-!
One analytic correction works on every line where the rank does not grow.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open scoped ContDiff

variable {P Z V : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

def ray (F : P × Z → V) (v : P) (y : ℝ × Z) := F (y.1 • v,y.2)

def center (F : P × Z → V) (x : Z) := tangentImage (fun z => F (0,z)) x

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ Z] [FiniteDimensional ℝ V] in
private theorem center_le {F : P × Z → V} (x : Z) (v : P)
    (hf : DifferentiableAt ℝ (ray F v) (0,x)) :
    center F x ≤ tangentImage (ray F v) (0,x) := by
  let g : Z → ℝ × Z := fun z => (0,z)
  have hg : DifferentiableAt ℝ g x := by unfold g; fun_prop
  have he : (fun z => F (0,z)) = ray F v ∘ g := by ext; simp [ray,g]
  unfold center tangentImage
  rw [he, fderiv_comp _ hf hg]
  rintro _ ⟨z,rfl⟩
  exact ⟨_,rfl⟩

theorem simultaneous (F : P × Z → V) (x : Z) (hf : AnalyticAt ℝ F (0,x)) :
    ∃ c : P → Z, AnalyticAt ℝ c 0 ∧ c 0 = x ∧
    (∀ᶠ p in 𝓝 (0:P), F (p,x) = F (0,x) → c p = x) ∧
    ∀ v : P, (∀ᶠ y in 𝓝 ((0:ℝ),x),
      finrank ℝ (tangentImage (ray F v) y) ≤ finrank ℝ (center F x)) →
      ∀ᶠ s in 𝓝 (0:ℝ), tangentImage (ray F v) (s,c (s • v)) = center F x := by
  let _ := FiniteDimensional.completeSpace ℝ P
  let _ := FiniteDimensional.completeSpace ℝ V
  let _ := FiniteDimensional.completeSpace ℝ Z
  let D := (fderiv ℝ (fun z => F (0,z)) x).toLinearMap
  let M := D.range
  let _ := FiniteDimensional.completeSpace ℝ M
  obtain ⟨σ,hσ⟩ := D.rangeRestrict.exists_rightInverse_of_surjective D.range_rangeRestrict
  obtain ⟨p,hp⟩ := M.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr M.subtype_injective)
  let π := p.toContinuousLinearMap
  have hh : AnalyticAt ℝ (π ∘ F) (0,x) := (π.analyticAt _).comp hf
  have hi (w : M) : fderiv ℝ (fun z => (π ∘ F) (0,z)) x (σ.toContinuousLinearMap w) = w := by
    have hd : DifferentiableAt ℝ (fun z => F (0,z)) x :=
      hf.differentiableAt.comp x (show DifferentiableAt ℝ (fun z : Z => ((0:P),z)) x by fun_prop)
    change fderiv ℝ (π ∘ (fun z => F (0,z))) x _ = _
    rw [fderiv_comp _ π.differentiableAt hd, π.hasFDerivAt.fderiv]
    change p (M.subtype ((D.rangeRestrict.comp σ) w)) = w
    rw [hσ]
    exact LinearMap.congr_fun hp w
  obtain ⟨C,hc,hx,hfix,he⟩ := correction _ x hh σ.toContinuousLinearMap hi
  let q := π (F (0,x))
  refine ⟨fun w => C (w,q),AnalyticAt.comp (f := fun p : P => (p,q)) hc (analyticAt_id.prod analyticAt_const),hx,?_,?_⟩
  · filter_upwards [hfix] with w hw
    intro hh'
    exact hw (congrArg π hh')
  intro v hr
  let f : ℝ × M → P × M := fun y => (y.1 • v,y.2)
  have hz : C (f (0,q)) = x := by simpa [f,q] using hx
  have hfa : AnalyticAt ℝ f (0,q) := (analyticAt_fst.smul analyticAt_const).prod analyticAt_snd
  have hc' : AnalyticAt ℝ (C ∘ f) (0,q) :=
    AnalyticAt.comp (by simpa [f,q] using hc) hfa
  have hg : AnalyticAt ℝ (ray F v) (0,x) := by
    have ha : AnalyticAt ℝ (fun y : ℝ × Z => (y.1 • v,y.2)) (0,x) :=
      (analyticAt_fst.smul analyticAt_const).prod analyticAt_snd
    exact AnalyticAt.comp (by simpa using hf) ha
  have heq : center F x = tangentImage (ray F v) (0,x) :=
    Submodule.eq_of_le_of_finrank_le (center_le x v hg.differentiableAt) hr.self_of_nhds
  have her : ∀ᶠ y in 𝓝 ((0:ℝ),q), π (ray F v (y.1,C (f y))) = y.2 :=
    hfa.continuousAt.eventually (show ∀ᶠ z in 𝓝 (f (0,q)), (π ∘ F) (z.1,C z) = z.2
      by simpa [f,q] using he)
  have hhg : AnalyticAt ℝ (ray F v) (0,(C ∘ f) (0,q)) := by simpa [hz] using hg
  have hhr : ∀ᶠ y in 𝓝 ((0:ℝ),(C ∘ f) (0,q)),
      finrank ℝ (tangentImage (ray F v) y) ≤ finrank ℝ M := by
    rw [Function.comp_apply,hz]
    exact hr
  have h := corrected_image _ π _ q hc' hhg her hhr
  filter_upwards [h] with s hs
  exact hs.trans ((congrArg (fun z => tangentImage (ray F v) (0,z)) hz).trans heq.symm)

end RankCompetition.TR05.Jet
