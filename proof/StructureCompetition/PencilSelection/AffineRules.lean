module

public import StructureCompetition.PencilSelection.SelectionGerm

/-!
# Two analytic rules on the affine part with identical tails

PENCIL-SELECTION.md §3. At large positive and negative
parameters both affine choices are literally the same function
of the reciprocal parameter.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open scoped ContDiff


variable {P : Prefix} {F G : ℝ[X]} {R : ℝ}
variable {g : ℝ → Selection}

theorem reciprocal_pullback {t : ℝ} (ht : t ≠ 0)
    (h : GoodNear P F G R (fun s => (s,1)) g t⁻¹) :
    GoodNear P F G R (fun s => (1,s)) (fun s => g s⁻¹) t := by
  have hc := continuousAt_id.inv₀ ht
  filter_upwards [hc.tendsto.eventually h,continuousAt_id.eventually_ne ht] with s hs hne
  have he : SelectsAt P F G R (1/s,1) (g s⁻¹) := by rw [one_div]; exact hs.1
  exact ⟨he.reciprocal hne,hs.2.comp (u := fun x : ℝ => x⁻¹) (contDiffAt_id.inv hne)⟩

theorem reciprocal_tail (h : GoodNear P F G R (fun s => (s,1)) g 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ t, B < |t| →
      GoodNear P F G R (fun s => (1,s)) (fun s => g s⁻¹) t := by
  obtain ⟨δ,hδ,hg⟩ := Metric.eventually_nhds_iff.mp (eventually_eventually_nhds.mpr h)
  refine ⟨δ⁻¹,inv_pos.mpr hδ,?_⟩
  intro t ht
  refine reciprocal_pullback (abs_pos.mp ((inv_pos.mpr hδ).trans ht)) (hg ?_)
  rw [Real.dist_eq,sub_zero,abs_inv]
  exact inv_lt_of_inv_lt₀ hδ ht

theorem affine_rules {D : Chart} {a b : ℝ} (hh : P.h ≠ 0)
    (ha : GoodRoot D P a) (hb : GoodRoot D P b) (hne : a ≠ b)
    (hi : GoodInfinity D P) (hr : Realizes P F G D) (R : ℝ) :
    ∃ (f : Bool → ℝ → Selection) (g : ℝ → Selection) (B : ℝ),
      0 < B ∧ (∀ t, ∃ i, GoodNear P F G R (fun s => (1,s)) (f i) t) ∧
      GoodNear P F G R (fun s => (s,1)) g 0 ∧
      ∀ t, B < |t| → ∀ i, f i t = g t⁻¹ := by
  obtain ⟨hl,g,hg⟩ := local_selections hh ha hb hne hi hr R
  obtain ⟨B,hB,hg'⟩ := reciprocal_tail hg
  obtain ⟨f,hf,ht⟩ := alternating_rules
    (p := GoodNear P F G R (fun s => (1,s))) (fun t => by
      obtain ⟨q,hq⟩ := hl t
      exact ⟨q,eventually_eventually_nhds.mpr hq⟩)
    (fun _ _ _ he hp => hp.congr he) hg'
  exact ⟨f,g,B+2,by linarith,hf,hg,ht⟩

end
end StructureCompetition.PencilSelection
