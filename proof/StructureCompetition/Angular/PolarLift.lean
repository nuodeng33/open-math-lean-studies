module

public import StructureCompetition.Angular.AngleChart

/-! Radial inversion at a given angle depends continuously on both the input angle and the requested output modulus. -/

@[expose] public section

namespace StructureCompetition.Angular
open Filter Topology Set
noncomputable section

open Real

variable {d : ℕ} {f : ℂ → ℂ} {φ : ℝ → ℝ} {ν : ℤ} {t s : ℝ}

variable {z : ℂ} {r : ℝ}

def polarLift (d : ℕ) (f : ℂ → ℂ) (u : ℝ × ℂ) :=
  liftRadius d f u.1 ‖u.2‖ • ray u.1

theorem MapData.nonzero (h : MapData d f φ ν) (hz : z≠0) : f z≠0 :=
  h.form.nonzero h.regular hz

theorem MapData.output (h : MapData d f φ ν) (hv : directed z t) :
    directed (f z) (φ t) := by
  have he : f z=‖z‖^d • f (ray t) := by rw [←h.form.scale];exact congrArg f hv
  rw [he]
  exact (h.value t).scale (by positivity)

theorem MapData.polar_eq (h : MapData d f φ ν) (hv : directed z t) :
    polarLift d f (t,f z)=z := by
  have he : f z=‖z‖^d • f (ray t) := by rw [←h.form.scale];exact congrArg f hv
  have hp := norm_ne_zero_iff.mpr (h.regular t)
  change (‖f z‖/‖f (ray t)‖)^((d:ℝ)⁻¹) • ray t=z
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤‖z‖^d),
    mul_div_cancel_right₀ _ hp,Real.pow_rpow_inv_natCast (norm_nonneg _) h.degree.ne']
  exact Eq.symm hv

theorem MapData.polar_continuous (h : MapData d f φ ν) : Continuous (polarLift d f) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  have hv : ContinuousAt (fun y : ℝ × ℂ => ‖f (ray y.1)‖) u :=
    (h.form.continuous.comp (ray_continuous.comp continuous_fst)).norm.continuousAt
  have hn : ContinuousAt (fun y : ℝ × ℂ => ‖y.2‖) u := continuous_snd.norm.continuousAt
  exact ((hn.div hv (norm_ne_zero_iff.mpr (h.regular _))).rpow_const
    (Or.inr (by positivity : 0≤(d:ℝ)⁻¹))).smul
    (ray_continuous.comp continuous_fst).continuousAt

theorem MapData.open_iff (h : MapData d f φ ν) (z : ℂ) :
    z∈openLocus f ↔ ∀ U∈𝓝 z, f '' U∈𝓝 (f z) := by
  simp only [openLocus,mem_ofPred_eq,IsOpenAtInTarget,h.onto.range_eq,closure_univ,nhdsWithin_univ]

theorem MapData.lift_open (h : MapData d f φ ν) (hz : z≠0) (hv : directed z t)
    (ht : Crossing φ t) : z∈openLocus f := by
  rw [h.open_iff]
  intro U hu
  have hh : polarLift d f ⁻¹' U∈𝓝 (t,f z) :=
    h.polar_continuous.continuousAt.preimage_mem_nhds (by rw [h.polar_eq hv];exact hu)
  obtain ⟨V,hv',W,hw,he⟩ := mem_nhds_prod_iff.mp hh
  have hy := h.output hv
  have hn := h.nonzero hz
  have hm : angleAt (φ t) ⁻¹' (φ '' V)∈𝓝 (f z) :=
    (hy.angle_at hn).preimage_mem_nhds (by rw [hy.angle_eq hn];exact ht _ hv')
  apply Filter.mem_of_superset (inter_mem hm hw)
  rintro y ⟨⟨s,hs,hs'⟩,hy'⟩
  refine ⟨polarLift d f (s,y),he ⟨hs,hy'⟩,?_⟩
  exact (h.realize h.form h.degree s (norm_nonneg y)).trans
    (by rw [hs'];exact Eq.symm (angle_directed _ _))

end
end StructureCompetition.Angular
