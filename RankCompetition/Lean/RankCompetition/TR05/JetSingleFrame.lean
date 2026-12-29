module

public import RankCompetition.TR05.JetOnes

/-!
Equivalence of the length-one block test and ordinary tangent independence, including arbitrary changes of the label type.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open Polynomial RankCompetition.TR05.Group RankCompetition.TR05.Confluence
variable {K Q I : Type} [Fintype I] [Fintype K] [DecidableEq K]
    (H : Chart K Q)

theorem ones_iff {r : ℕ} (e : I ≃ Fin r) :
    Ordinary H r ↔ FullFrame H (fun _ : I => 1) := by
  have hc : Fintype.card I = r := (Fintype.card_congr e).trans (Fintype.card_fin _)
  have hdim : Fintype.card (Slots (fun _ : I => 1) K) = finrank ℝ (Fin r → Tang K) := by
    rw [slots_size]
    simp only [sum_const,card_univ,smul_eq_mul,mul_one,Tang,Pt,hc,finrank_pi_fintype,
      finrank_prod,Module.finrank_self,Fintype.card_fin]
    ring
  constructor
  · rintro ⟨x,hx⟩
    let p : I → K → ℝ[X] := fun i k => C (x (e i) k)
    have h : (fun j => ev (p (e.symm j)) 0) = x := by
      funext j k
      simp [ev,p]
    have h₁ := ones_range H e p
    rw [h] at h₁
    refine ⟨p,linearIndependent_iff_card_eq_finrank_span.mpr ?_⟩
    change _ = finrank ℝ (room H.mask p (fun _ => 1))
    rw [← h₁,LinearMap.finrank_range_of_inj hx,hdim]
  rintro ⟨p,hp⟩
  rw [linearIndependent_iff_card_eq_finrank_span,hdim] at hp
  change _ = finrank ℝ (room H.mask p (fun _ => 1)) at hp
  rw [← ones_range H e] at hp
  let x := fun j => ev (p (e.symm j)) 0
  refine ⟨x,LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp ?_)⟩
  have he := (Growth.assemble (tangent H) x).finrank_range_add_finrank_ker
  change finrank ℝ (Fin r → Tang K) = finrank ℝ (Growth.assemble (tangent H) x).range at hp
  omega

end RankCompetition.TR05.Jet
