module

public import StructureCompetition.PencilSelection.AnalyticTilt

/-!
# Analytic midpoint rules at the lower direction

PENCIL-SELECTION.md §3. First apply the implicit
function theorem with the inverse separation and the normalized tilt as
joint variables. Then fix a nonzero inverse separation and use the
original reciprocal projective coordinate.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open scoped ContDiff


variable {D : Chart} {P : Prefix}

theorem GoodInfinity.tilt_branch (h : GoodInfinity D P) (hh : P.h ≠ 0) :
    ∃ g : Pair → ℝ, g (0,0) = D.midpoint P ∧
      ∀ᶠ z in 𝓝 ((0,0) : Pair), ContDiffAt ℝ ω g z ∧
        TiltGuard D P (g z) z.1 z.2 ∧ D.tiltEquation P (g z) z.1 z.2 = 0 := by
  have hr : D.midSlope P * D.midpoint P + D.midConstant P = 0 := by
    rw [Chart.midpoint,mul_div_cancel₀ _ (h.midSlope_ne hh),neg_add_cancel]
  let f := fun z : Pair × ℝ => D.tiltEquation P z.2 z.1.1 z.1.2
  have ha : ContDiffAt ℝ ω f ((0,0),D.midpoint P) :=
    ((h.tilt_initial (D.midpoint P)).analytic (a := ((0,0),D.midpoint P))
      contDiffAt_snd contDiffAt_fst.fst contDiffAt_fst.snd).2.2
  obtain ⟨g,hg,hc,he⟩ := analytic_crossing ha (h.midSlope_ne hh) (h.tilt_affine hh) hr
  have hi : TiltGuard D P (g (0,0)) 0 0 := hg.symm ▸ h.tilt_initial _
  refine ⟨g,hg,?_⟩
  filter_upwards [hi.persistence hc contDiffAt_fst contDiffAt_snd,he] with z h₁ h₂
  exact ⟨h₂.2,h₁,h₂.1⟩

theorem GoodInfinity.local_tilt (h : GoodInfinity D P) (hh : P.h ≠ 0) (R : ℝ) :
    ∃ (w : ℝ) (m : ℝ → ℝ), w ≠ 0 ∧ R < 2*(1/w) ∧ 0 < 1/w ∧
      ∀ᶠ s in 𝓝 (0:ℝ), ContDiffAt ℝ ω m s ∧
        TiltGuard D P (m s) w (s/w^2) ∧ D.tiltEquation P (m s) w (s/w^2) = 0 := by
  obtain ⟨g,_,he⟩ := h.tilt_branch hh
  have hf : Tendsto (fun r : ℝ => (r⁻¹,(0:ℝ))) atTop (𝓝 (0,0)) :=
    tendsto_inv_atTop_zero.prodMk_nhds tendsto_const_nhds
  obtain ⟨r,hg,hp,hr⟩ := ((hf.eventually (eventually_eventually_nhds.mpr he)).and
    ((eventually_gt_atTop (0:ℝ)).and (eventually_gt_atTop R))).exists
  let w := r⁻¹
  have hw : 1/w = r := by simp [w]
  let j := fun s : ℝ => (w,s/w^2)
  have hj (s : ℝ) : ContDiffAt ℝ ω j s :=
    contDiffAt_const.prodMk (contDiffAt_id.div_const _)
  have ht : Tendsto j (𝓝 0) (𝓝 (r⁻¹,0)) := by
    simpa [j,w] using (hj 0).continuousAt.tendsto
  refine ⟨w,g ∘ j,inv_ne_zero hp.ne',by rw [hw]; linarith,by rwa [hw],?_⟩
  filter_upwards [ht.eventually hg] with s hs
  exact ⟨hs.1.comp s (hj s),hs.2⟩

end
end StructureCompetition.PencilSelection
