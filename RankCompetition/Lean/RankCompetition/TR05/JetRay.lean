module

public import RankCompetition.TR05.JetDeform

/-!
A rank attained on a splitting line is attained away from the central point.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open Polynomial RankCompetition.TR05.Group
variable {I K Q : Type} [Fintype I] [Fintype K] [Fintype Q] [DecidableEq K]
    {b : I → ℕ}

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

def jac {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (f : Z → Q → ℝ) (x : Z) := (fderiv ℝ f x).toLinearMap

theorem optimal {f : Z → Q → ℝ} (hp : PMap f) :
    General (Growth.Maximal (jac f)) :=
  Growth.maximal (jac f) (derivative_vector hp)

theorem nonzero_time {f : ℝ × Z → Q → ℝ} (hp : PMap f)
    (x : ℝ × Z) : ∃ s : ℝ, s ≠ 0 ∧ ∃ y,
      finrank ℝ (tangentImage f x) ≤ finrank ℝ (tangentImage f (s,y)) := by
  have ht : General (fun x : ℝ × Z => x.1 ≠ 0) :=
    ⟨_,PMap.fst.scalar,⟨(1,0),one_ne_zero⟩,fun _ h => h⟩
  obtain ⟨⟨s,y⟩,hm,hne⟩ := ((optimal hp).and ht).some
  exact ⟨s,hne,y,hm x⟩

omit [FiniteDimensional ℝ Z] in
theorem chain_range {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : Z → Q → ℝ} {g : Y → Z} {h : Y → Q → ℝ} {y : Y}
    (he : h =ᶠ[𝓝 y] f ∘ g) (hf : DifferentiableAt ℝ f (g y))
    (hg : DifferentiableAt ℝ g y) :
    tangentImage h y ≤ tangentImage f (g y) := by
  unfold tangentImage
  rw [he.fderiv_eq,fderiv_comp _ hf hg]
  rintro _ ⟨u,rfl⟩
  exact ⟨_,rfl⟩

omit [DecidableEq K] in
theorem zero_deform (A : Q → Finset K) (b : I → ℕ) (i : I) (hi : 0 < b i)
    (y : ℝ × Data b K) :
    tangentImage (through (deform A b i) 0) y ≤ tangentImage (output A b) y.2 := by
  have h : through (deform A b i) 0 = output A b ∘ Prod.snd := by
    funext p
    have he : terms b i (0,p.1) = coeffs b := by
      funext j
      refine LinearMap.ext fun f => ?_
      by_cases hj : i = j
      · subst j
        simp only [terms,ite_true,coeffs,lcoeff_apply]
        simpa only [Nat.sub_add_cancel hi] using extract_zero (b i-1) p.1 f
      simp [terms,hj]
    simp only [through,ray,Prod.smul_mk,smul_eq_mul,mul_zero,mul_one,deform,he,output,
      Function.comp_apply]
  exact chain_range (EventuallyEq.of_eq h) (analytic_vector (fixed_poly A _) _).differentiableAt
    differentiableAt_snd

omit [DecidableEq K] in
theorem central (A : Q → Finset K) (x : Data b K) {i : I} (hi : 0 < b i) (a : ℝ) :
    tangentImage (output A b) x ≤ tangentImage (through (deform A b i) a) (0,x) := by
  let g : Data b K → ℝ × Data b K := fun z => (0,z)
  have he : output A b = through (deform A b i) a ∘ g := by
    funext z
    simpa [through,ray,g] using! (deform_center A z i hi 0).symm
  exact chain_range (EventuallyEq.of_eq he)
    (analytic_vector (through_poly _ _ _ _) _).differentiableAt (by fun_prop)

end RankCompetition.TR05.Jet
