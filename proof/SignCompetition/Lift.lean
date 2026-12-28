module

public import SignCompetition.Patch

/-! Local lifts at regular coordinates, including the repeated-root case. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Polynomial SignBudget Filter Topology StructureCompetition

namespace SignCompetition.Four
open Coordinates

variable {b : ℝ}

/-- Specify the root at the given point. No global branch is required. -/
theorem recover_base (hb : b < 1) {s : Bool} {p : Params 4} (hp : p ∈ patch s) :
    let u := output 4 b p
    let c := data hb u
    lead hb u ≠ 0 ∧ (alpha c ≠ 0 ∨ V c * Coordinates.W c ≠ 0) ∧
    ∃ y : ℝ, 0 < y ∧ Z c = alpha c*y - V c * Coordinates.W c / (2*y) ∧
      recover hb u y ∈ region s ∧ frame (recover hb u y) = p := by
  obtain ⟨⟨l, ⟨a, h, r⟩, e, α, F, G⟩, ⟨hl, _, he, hα⟩, rfl⟩ := hp
  let p := seed l a h r α e F G
  let u := output 4 b p
  change l ∈ side s at hl
  change 0 < e at he
  change α ≠ 0 ∨ F*G ≠ 0 at hα
  have hd : (program 4 p).natDegree ≤ 16 := (program_feasible 4 p).bound
  have heval : ∀ x, (program 4 p).eval x = l *
      shape h r α (-2*e*F) (-2*e*G) (α*e^2-2*F*G) (x+a) :=
    seed_eval l a h r α e F G
  obtain ⟨h₁, h₂, h₃⟩ := read_shape hb hd (side_ne hl) heval
  change lead hb u = l at h₁
  change shift hb u = a at h₂
  change data hb u = _ at h₃
  obtain ⟨dh, dr, dα, dv, dw, dz⟩ :=
    decode h r α (-2*e*F) (-2*e*G) (α*e^2-2*F*G)
  have hf : recover hb u (e^2) = (l, (a, trimTop h, trimLow r), e, α, F, G) := by
    simp only [recover, h₁, h₂, h₃, dh, dr, dα, dv, dw, Real.sqrt_sq he.le]
    have haux (t : ℝ) : -(-2 * e * t) / (2*e) = t := by field_simp
    rw [haux, haux]
  change lead hb u ≠ 0 ∧ (alpha (data hb u) ≠ 0 ∨ V (data hb u) * Coordinates.W (data hb u) ≠ 0) ∧
    ∃ y : ℝ, 0 < y ∧ Z (data hb u) = alpha (data hb u)*y -
      V (data hb u) * Coordinates.W (data hb u) / (2*y) ∧
      recover hb u y ∈ region s ∧ frame (recover hb u y) = p
  refine ⟨h₁.trans_ne (side_ne hl), ?_, e^2, by positivity, ?_, ?_, ?_⟩
  · rw [h₃, dα, dv, dw]
    rcases hα with hα | hα
    · exact Or.inl hα
    · obtain ⟨hF, hG⟩ := mul_ne_zero_iff.mp hα
      exact Or.inr (by positivity)
  · rw [h₃, dz, dα, dv, dw]
    field_simp
  · rw [hf]
    exact ⟨hl, mem_univ _, he, hα⟩
  · rw [hf]
    exact seed_trim _ _ _ _ _ _ _ _

/-- A neighborhood of each point of this patch covers a relative
neighborhood in the full output closure, using the same patch. -/
theorem patch_open (hb : b < 1) (s : Bool) :
    IsOpenMap (restrictToTarget (output 4 b) (patch s)) := by
  rw [isOpenMap_restrictToTarget_iff_subset_glaeserStep]
  intro p hp
  rw [mem_glaeserStep_iff]
  refine ⟨hp, ?_⟩
  intro U hU
  let u := output 4 b p
  obtain ⟨hl, hn, y, hy, hy', hreg, hframe⟩ := recover_base hb hp
  have hd : ContinuousAt (data hb) u := data_cont hl
  obtain ⟨Y, hY, hY0, hlocal⟩ := fold_lift
    (continuous_alpha.continuousAt.comp hd) (continuous_V.continuousAt.comp hd)
    (continuous_W.continuousAt.comp hd) (continuous_Z.continuousAt.comp hd) hy hn hy'
  have hc : ContinuousAt (fun v => recover hb v (Y v)) u :=
    recover_cont hl hY (hY0.symm ▸ hy)
  have hkeep : ∀ᶠ v in 𝓝 u, recover hb v (Y v) ∈ region s :=
    hc.eventually ((open_region s).eventually_mem (by change recover hb u (Y u) ∈ region s; rw [hY0]; exact hreg))
  have hmove : ∀ᶠ v in 𝓝 u, frame (recover hb v (Y v)) ∈ U :=
    (continuous_frame.continuousAt.comp hc).preimage_mem_nhds (by
      change U ∈ 𝓝 (frame (recover hb u (Y u)))
      rw [hY0, hframe]
      exact hU)
  change ∀ᶠ v in 𝓝[closure (range (output 4 b))] u,
    v ∈ output 4 b '' (U ∩ patch s)
  filter_upwards [self_mem_nhdsWithin, hmove.filter_mono nhdsWithin_le_nhds,
    hkeep.filter_mono nhdsWithin_le_nhds, hlocal.filter_mono nhdsWithin_le_nhds,
    ((lead_cont hb).continuousAt.eventually_ne hl).filter_mono nhdsWithin_le_nhds]
    with v hv hU' hreg' hY' hl'
  exact ⟨_, ⟨hU', mem_image_of_mem frame hreg'⟩,
    recover_eq hv hl' hY'.1 (hY'.2 (closure_values hv hl').nonneg)⟩

theorem patch_stable (hb : b < 1) (s : Bool) :
    patch s ⊆ stableCore (output 4 b) :=
  subset_stableCore_of_isOpenMap _ (patch_open hb s)

theorem patch_component (hb : b < 1) (s : Bool) :
    ∃! c : ConnectedComponents (stableCore (output 4 b)),
      patch s ⊆ stableComponentSet (output 4 b) c :=
  connected_subset_stableCore_subset_component _
    (path_patch s).isConnected (patch_stable hb s)

end SignCompetition.Four
