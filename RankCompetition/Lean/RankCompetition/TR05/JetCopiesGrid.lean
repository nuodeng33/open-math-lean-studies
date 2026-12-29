module

public import RankCompetition.TR05.JetCopiesBase

/-!
Repeated row extension with a single capacity check on the three-dimensional core.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Replicate
open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
variable {d t k r c : ℕ} {n : Fin d → ℕ} {S T : Finset (Fin d)} {p : Full n} {i : Fin d}

theorem ExistsAt.more (h : ExistsAt p S t k) (hi : i ∉ S) (hn : 0 < n i)
    (hc : t*((n i-1) + ∑ j ∈ S, (n j-1)) + k ≤ ∏ j ∈ S, n j) :
    ExistsAt p (insert i S) (n i*t) (n i*k) := by
  obtain ⟨I,U,b,hb,he,hk,hh,hf⟩ := h
  refine ⟨Fin (n i) × I,inferInstance,copies b,fun j => hb j.2,?_,?_,?_,?_⟩
  · rw [copy_sum,Fintype.card_fin,he]
  · rw [Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_le_mul_left _ hk
  · rw [Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_lt_mul_of_pos_left hh hn
  refine add_mode p hi Prod.fst (fun j => hb j.2) (fun j => hf.restrict (choose j) (fun _ => le_rfl)) ?_
  intro j
  let _ : DecidableEq (Fin (n i) × I) := fun _ _ => Classical.propDecidable _
  have hx := sum_add_sum_compl (fiber (Prod.fst : Fin (n i) × I → Fin (n i)) j) (copies b)
  rw [copy_at,copy_sum,he,Fintype.card_fin] at hx
  rw [demand,copy_at,copy_row,he]
  rw [mul_add,mul_comm t (n i-1)] at hc
  have ht : (n i-1)*t+t=n i*t := by rw [← Nat.succ_mul,show (n i-1).succ=n i by omega]
  have hu : (∑ x ∈ (fiber (Prod.fst : Fin (n i) × I → Fin (n i)) j)ᶜ, copies b x) =
      (n i-1)*t := by omega
  rw [hu]
  omega

theorem ExistsAt.grid (h : ExistsAt p S t k) (hd : Disjoint T S) (hn : ∀ j ∈ T, 0 < n j)
    (hc : t*((∑ j ∈ T, (n j-1)) + ∑ j ∈ S, (n j-1)) + k ≤ ∏ j ∈ S, n j) :
    ExistsAt p (T ∪ S) ((∏ j ∈ T, n j)*t) ((∏ j ∈ T, n j)*k) := by
  induction T using Finset.induction_on with
  | empty => simpa using h
  | @insert i T hi ih =>
    obtain ⟨hi',hd⟩ := disjoint_insert_left.mp hd
    rw [sum_insert hi] at hc
    have hT := ih hd (fun j hj => hn j (mem_insert_of_mem hj))
      ((Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _).trans hc)
    rw [insert_union,prod_insert hi,mul_assoc,mul_assoc]
    apply hT.more (by simp [hi,hi']) (hn i (mem_insert_self _ _))
    rw [sum_union hd,prod_union hd,← add_assoc,mul_assoc,
      ← Nat.left_distrib]
    exact Nat.mul_le_mul_left _ hc

end Replicate

end RankCompetition.TR05.Jet
