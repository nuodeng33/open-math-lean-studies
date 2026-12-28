module

public import StructureCompetition.SignedGluing.SmoothAssembly

/-!
# Uniform inverse bounds without choosing an inverse matrix

FIVE-JOINT.md §2. Restrict the linear coefficient frame to the unit
sphere. The reciprocal of the output norm is continuous there, jointly
with the recovered prefix.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

variable {A : Set TrialSpace}

theorem frame_positive {x : TrialSpace} (h : window x) {v : Coords} (hv : ‖v‖ = 1) :
    0 < ‖frameMap (base x) v‖ := by
  have hn : v ≠ 0 := by intro hz;rw [hz,norm_zero] at hv;exact zero_ne_one hv
  exact norm_pos_iff.mpr (fun he => hn (frame_map_injective h.base_h
    (he.trans (frame_zero _).symm)))

theorem frame_sphere (hA : IsCompact A) (hw : ∀ x ∈ A, window x) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ x ∈ A, ∀ v : Coords, ‖v‖ = 1 → ‖frameMap (base x) v‖⁻¹ ≤ L := by
  let f (z : TrialSpace × Coords) := ‖frameMap (base z.1) z.2‖⁻¹
  let S := Metric.sphere (0 : Coords) 1
  have hs : ContinuousOn f (A ×ˢ S) := by
    intro z hz
    have h := hw z.1 hz.1
    have hv : ‖z.2‖ = 1 := by simpa [S,Metric.mem_sphere] using hz.2
    have hi : ContDiffAt ℝ 1 (fun p : TrialSpace × Coords => p) z := contDiffAt_id
    have ht := (h.smooth.comp hi.fst).frame_smooth hi.snd
    exact (ht.continuousAt.norm.inv₀ (frame_positive h hv).ne').continuousWithinAt
  obtain ⟨L,hL⟩ := (hA.prod (isCompact_sphere (0:Coords) 1)).exists_bound_of_continuousOn hs
  refine ⟨max 1 L,le_max_left ..,fun x hx v hv => ?_⟩
  have hb := hL (x,v) ⟨hx,by simpa [Metric.mem_sphere] using hv⟩
  exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le (hb.trans (le_max_right ..)))

theorem frame_control (hA : IsCompact A) (hw : ∀ x ∈ A, window x) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ x ∈ A, ∀ v : Coords, ‖v‖ ≤ L*‖frameMap (base x) v‖ := by
  obtain ⟨L,hL,he⟩ := frame_sphere hA hw
  refine ⟨L,hL,fun x hx v => ?_⟩
  by_cases hz : v = 0
  · rw [hz,frame_zero,norm_zero,norm_zero,mul_zero]
  have hp := norm_pos_iff.mpr hz
  have h₁ : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ hp.ne']
  have ht := frame_positive (hw _ hx) h₁
  have hl := (inv_le_iff_one_le_mul₀ ht).mp (he x hx _ h₁)
  rw [frame_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)] at hl
  field_simp at hl
  linarith only [hl]

end
end StructureCompetition.SignedGluing
