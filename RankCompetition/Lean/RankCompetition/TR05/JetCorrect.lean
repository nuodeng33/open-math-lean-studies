module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Tactic

/-!
An analytic parameter correction valid for all splitting directions at once.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open scoped ContDiff
variable {P Z Q : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q]

/-- Only the parameter directions on a right inverse are used for correction.
The prescribed projected output is an independent analytic parameter. -/
theorem correction (B : P × Z → Q) (x : Z) (hb : AnalyticAt ℝ B (0,x))
    (σ : Q →L[ℝ] Z)
    (hσ : ∀ w, fderiv ℝ (fun z => B (0,z)) x (σ w) = w) :
    ∃ C : P × Q → Z, AnalyticAt ℝ C (0,B (0,x)) ∧ C (0,B (0,x)) = x ∧
      (∀ᶠ p in 𝓝 (0:P), B (p,x) = B (0,x) → C (p,B (0,x)) = x) ∧
      ∀ᶠ y in 𝓝 ((0:P),B (0,x)), B (y.1,C y) = y.2 := by
  let t : P × Q := (0,B (0,x))
  let R : (P × Q) × Q → Q := fun y => B (y.1.1,x + σ y.2) - y.1.2
  have hform : ContDiffAt ℝ ω R (t,0) := by
    apply ContDiffAt.sub
    · refine ContDiffAt.comp _ ?_ (contDiffAt_fst.fst.prodMk
        (contDiffAt_const.add (σ.contDiff.contDiffAt.comp _ contDiffAt_snd)))
      simpa [t] using (hb.contDiffAt (n := ω))
    · exact contDiffAt_fst.snd
  have h0 : (ω : ℕ∞ω) ≠ 0 := by simp
  have hi : (fderiv ℝ R (t,0) ∘L ContinuousLinearMap.inr ℝ (P × Q) Q).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.refl ℝ Q,?_⟩
    let l (w : Q) := (t,w)
    have hl : HasFDerivAt l (ContinuousLinearMap.inr ℝ (P × Q) Q) 0 :=
      (hasFDerivAt_const t 0).prodMk (hasFDerivAt_id _)
    have h₁ := ((hform.differentiableAt h0).hasFDerivAt.comp (0:Q) hl)
    have hdz : DifferentiableAt ℝ (fun z => B (0,z)) x :=
      hb.differentiableAt.comp x (show DifferentiableAt ℝ (fun z : Z => ((0:P),z)) x by fun_prop)
    have h₂ := hdz.hasFDerivAt
    have e : x + σ 0 = x := by simp
    have hg : HasFDerivAt (fun z => B (0,z)) (fderiv ℝ (fun z => B (0,z)) x) (x + σ 0) :=
      e.symm ▸ h₂
    have hh := (hg.comp (0:Q) (σ.hasFDerivAt.const_add x)).sub_const t.2
    have heq := h₁.unique hh
    rw [heq]
    exact ContinuousLinearMap.ext fun w => (hσ w).symm
  let c := hform.implicitFunction h0 hi
  have hc : AnalyticAt ℝ c t := (hform.contDiffAt_implicitFunction h0 hi).analyticAt
  have hc0 : c t = 0 := hform.implicitFunction_apply_self h0 hi
  refine ⟨fun y => x + σ (c y),?_,?_,?_,?_⟩
  · exact (contDiffAt_const.add (σ.contDiff.contDiffAt.comp t hc.contDiffAt)).analyticAt
  · change x + σ (c t) = x
    rw [hc0,map_zero,add_zero]
  · have ht : Tendsto (fun p : P => ((p,B (0,x)),(0:Q))) (𝓝 0) (𝓝 (t,0)) :=
      (tendsto_id.prodMk_nhds tendsto_const_nhds).prodMk_nhds tendsto_const_nhds
    filter_upwards [ht.eventually (hform.eventually_apply_eq_iff_implicitFunction h0 hi)]
      with p h
    intro hp
    have e : c (p,B (0,x)) = 0 := h.mp (by simp [R,t,hp])
    rw [e,map_zero,add_zero]
  filter_upwards [hform.eventually_apply_implicitFunction h0 hi] with y hy
  have hz : R (t,0) = 0 := by simp [R,t]
  exact sub_eq_zero.mp (hy.trans hz)

end RankCompetition.TR05.Jet
