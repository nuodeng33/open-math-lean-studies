module

public import RankCompetition.TR05.JetStationary

/-!
Compute the image of the differential after correcting one output chart.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open scoped ContDiff

variable {Q V Z : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

def tangentImage {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (G : Y → V) (x : Y) := (fderiv ℝ G x).toLinearMap.range

theorem corrected_image (G : ℝ × Z → V) (π : V →L[ℝ] Q) (C : ℝ × Q → Z) (q : Q)
    (hc : AnalyticAt ℝ C (0,q)) (hg : AnalyticAt ℝ G (0,C (0,q)))
    (he : ∀ᶠ y in 𝓝 ((0:ℝ),q), π (G (y.1,C y)) = y.2)
    (hr : ∀ᶠ y in 𝓝 ((0:ℝ),C (0,q)), finrank ℝ (tangentImage G y) ≤ finrank ℝ Q) :
    ∀ᶠ s in 𝓝 (0:ℝ), tangentImage G (s,C (s,q)) = tangentImage G (0,C (0,q)) := by
  let _ := FiniteDimensional.completeSpace ℝ Z
  let _ := FiniteDimensional.completeSpace ℝ V
  let p (y : ℝ × Q) := (y.1,C y)
  let B := G ∘ p
  have h : AnalyticAt ℝ p (0,q) := analyticAt_fst.prod hc
  have h₁ : ∀ᶠ y in 𝓝 ((0:ℝ),q), DifferentiableAt ℝ p y :=
    (h.contDiffAt (n := 1)).eventually (by simp) |>.mono
      fun _ hy => hy.differentiableAt one_ne_zero
  have h₂ : ∀ᶠ y in 𝓝 (p (0,q)), DifferentiableAt ℝ G y :=
    (hg.contDiffAt (n := 1)).eventually (by simp) |>.mono
      fun _ hy => hy.differentiableAt one_ne_zero
  refine stationary B q π (fun y => tangentImage G (p y)) he ?_
  filter_upwards [h₁,h.continuousAt.eventually (h₂.and hr)] with y hy hy'
  refine ⟨hy'.1.comp _ hy,?_,hy'.2⟩
  intro u
  dsimp only [B]
  rw [fderiv_comp _ hy'.1 hy]
  exact ⟨_,rfl⟩

end RankCompetition.TR05.Jet
