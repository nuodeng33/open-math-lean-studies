module

public import RankCompetition.TR05.JetOrdinary
public import RankCompetition.TR05.JetTransport

/-!
The single-position frame is exactly the sum of ordinary tangent spaces.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open Polynomial RankCompetition.TR05.Group RankCompetition.TR05.Confluence

variable {K Q I : Type} [Fintype K] [DecidableEq K]
    (H : Chart K Q)

omit [Fintype K] [DecidableEq K] in
theorem at_origin (F : Q → ℝ[X]) : ev F 0 = term F 0 := by
  funext z
  change (F z).eval 0 = (F z).coeff 0
  rw [← taylor_coeff_zero,taylor_zero]

theorem tangent_room (p : I → K → ℝ[X]) (i : I) (u : Tang K) :
    tangent H (ev (p i) 0) u ∈ room H.mask p (fun _ => 1) := by
  rw [tangent_apply,← ev_base,← ev_diff,at_origin,at_origin]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (base_in _ _ _ i (by decide)))
    (diff_in _ _ _ _ (by decide))

theorem ones_range {r : ℕ} (e : I ≃ Fin r) (p : I → K → ℝ[X]) :
    (Growth.assemble (tangent H) (fun j => ev (p (e.symm j)) 0)).range =
      room H.mask p (fun _ => 1) := by
  apply le_antisymm
  · rintro _ ⟨u,rfl⟩
    rw [Growth.assemble_apply]
    exact Submodule.sum_mem _ fun i _ => tangent_room _ _ _ _
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨i,z⟩,rfl⟩
  have hm (u : Tang K) : tangent H (ev (p i) 0) u ∈
      (Growth.assemble (tangent H) (fun j => ev (p (e.symm j)) 0)).range := by
    simpa only [e.symm_apply_apply] using
      Growth.block_mem (tangent H) (fun j => ev (p (e.symm j)) 0) (e i) u
  cases z with
  | none =>
    have he := hm (1,0)
    rw [tangent_apply,← ev_base,at_origin] at he
    simp only [one_smul,map_zero,add_zero] at he
    exact he
  | some z =>
    obtain ⟨k,j⟩ := z
    have he := hm (0,Pi.single k 1)
    rw [tangent_apply] at he
    change (0:ℝ) • _ + H.der _ (Pi.single k 1) ∈ _ at he
    rw [zero_smul,zero_add,← ev_diff,at_origin,diff_single] at he
    change term (anglePoly H.mask (p i) k) j.val ∈ _
    rw [show j.val = 0 from Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt)]
    exact he

end RankCompetition.TR05.Jet
