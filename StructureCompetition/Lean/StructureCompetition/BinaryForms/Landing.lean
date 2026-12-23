module

public import StructureCompetition.BinaryForms.AngularRatio

/-! A simple angular solution which points into the disk lands on one of the finitely many rotated branches. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

open Metric

variable {d : ℕ} {H : ℂ[X]} {q t : ℂ} {B T : ℂ → ℂ}

theorem finite_unity (hd : 0<d) : {ζ : ℂ | ζ^d=1}.Finite := by
  have hn : (X^d-1:ℂ[X])≠0 := by
    intro hh
    have he := congrArg (eval 0) hh
    simp only [eval_sub,eval_pow,eval_X,zero_pow hd.ne',eval_one,zero_sub,eval_zero] at he
    exact neg_ne_zero.mpr one_ne_zero he
  exact (finite_setOfPred_isRoot hn).subset (fun ζ hζ => by
    rw [Set.mem_ofPred,IsRoot,eval_sub,eval_pow,eval_X,eval_one,sub_eq_zero]
    exact hζ)

theorem ClosedRatio.land (h : ClosedRatio d H B) (hq : ‖q‖=1)
    (hT : LocalRatio d H q t T)
    (hi : ∀ᶠ r in 𝓝[<] (1:ℝ), inverseTrace T (radiusPoint q r)∈unitDisk) :
    ∃ ζ : ℂ, ζ^d=1 ∧ turnedRatio B ζ q=t := by
  have hh := radius_limit hq
  have hv := hh.mono_right nhdsWithin_le_nhds
  have he : ∀ᶠ r in 𝓝[<] (1:ℝ), ∃ ζ∈{ζ : ℂ | ζ^d=1},
      turnedRatio B ζ (radiusPoint q r)=T (radiusPoint q r) := by
    filter_upwards [hi,hh.eventually eventually_mem_nhdsWithin,hv.eventually hT.root]
      with r hr hr' hg
    exact h.exhaust hr' hg hr
  obtain ⟨ζ,hζ,hf⟩ := (frequently_exists_finite (finite_unity h.data.positive)).mp
    he.frequently
  have hc := ((h.turn hζ).closed q (mem_closed_disk.mpr hq.le)).mono
    (show unitDisk⊆closedBall 0 1 from ball_subset_closedBall)
  exact ⟨ζ,hζ,(tendsto_nhds_unique_of_frequently_eq (hc.tendsto.comp hh)
    (hT.diff.continuousAt.tendsto.comp hv) hf).trans hT.value⟩

theorem ArcMatch.land {P : ℝ[X]} {x y a u : ℝ} {A : ℕ → ℂ} {φ : ℝ → ℝ}
    (h : ArcMatch d P x y a φ) (ha : FourierData d P A)
    (hb : ClosedRatio d (diskPolynomial d A) B)
    (hu : u∈Ioo x y) : ∃ ζ : ℂ, ζ^d=1 ∧ turnedRatio B ζ (cis (φ u))=angularRatio φ u := by
  obtain ⟨T,hT,he⟩ := h.local_solves ha hb.data.positive hu
  obtain ⟨c,hc,hφ⟩ := h.deriv _ hu
  have hd : DifferentiableAt ℂ (inverseTrace T) (cis (φ u)) := differentiableAt_id.mul hT.diff
  have hg : ‖inverseTrace T (cis (φ u))‖=1 := he.self_of_nhds ▸ circle_norm _
  exact hb.land (circle_norm _) hT (radial_inside (inv_pos.mpr hc) hg
    (radial_log_match hφ hc hd he))

end
end StructureCompetition.BinaryForms
