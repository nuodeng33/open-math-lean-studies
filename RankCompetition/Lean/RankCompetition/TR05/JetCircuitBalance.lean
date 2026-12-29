module

public import RankCompetition.TR05.JetCircuitBurden
public import RankCompetition.TR05.JetCircuitFill

/-!
The received dimensions add to the target count. Inactive indices can be added after each local test.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open RankCompetition.TR05.Group
namespace Circuit
open Polynomial
variable {I A B : Type} {s d r : ℕ}

namespace Layout
variable [Fintype I] {a b : ℕ} {L : Layout I} (H : L.Valid a b r)
    {i j k : I} (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b)

include H hab in
theorem total : (∑ j, L.burden a b r j) =
    r*(Fintype.card I+(a+b-3)) + ∑ i, L.multiplicity i := by
  have h₁ : (∑ j, L.primary (L.main.symm j)) = ∑ i, L.primary i :=
    Equiv.sum_comp L.main.symm L.primary
  have h₂ (k : I) :
      (∑ j, if L.marked k ∧ L.side k = j then L.second k else 0) =
      if L.marked k then L.second k else 0 := by
    by_cases h : L.marked k <;> simp [h]
  have he := sum_congr (s₁:=univ) rfl (fun i _ => single_total H hab i)
  simp only [sum_add_distrib] at he
  unfold burden
  rw [sum_add_distrib,sum_comm (f:=fun j k => if L.marked k ∧ L.side k = j then L.second k else 0)]
  simp_rw [h₂]
  rw [sum_add_distrib,sum_add_distrib,h₁,he,sum_const,card_univ,smul_eq_mul,← sum_mul,H.count]
  ring

theorem finish_others {d : ℕ} (z : I → Seed (Fin a) (Fin b)) (S : Finset I)
    (hz : ∀ t ∉ S, z t = 0) (hd : d ≤ finrank ℝ (L.least z j))
    (hadd : d + ∑ t ∈ Sᶜ, L.size t = L.burden a b r j) (ht : L.burden a b r j ≤ a*b) :
    ∃ z : I → Seed (Fin a) (Fin b), L.burden a b r j ≤ finrank ℝ (L.least z j) := by
  have he : d + ∑ t ∈ Sᶜ, L.size t ≤ Fintype.card (Fin a) * Fintype.card (Fin b) := by
    rw [Fintype.card_fin,Fintype.card_fin,hadd];exact ht
  obtain ⟨t,ht',_⟩ := L.fill z Sᶜ (fun i hi => hz i (mem_compl.mp hi)) hd he
  exact ⟨t,hadd.ge.trans ht'⟩

end Layout

end Circuit

end RankCompetition.TR05.Jet
