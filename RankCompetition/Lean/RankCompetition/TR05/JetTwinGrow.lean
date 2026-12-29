module

public import RankCompetition.TR05.JetTwinUnion
public import RankCompetition.TR05.JetCircuitRoutes

/-!
At a new axis use both consecutive integral lengths, paying only for the requested total.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Twin
open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
variable {d t k r c : ℕ} {n : Fin d → ℕ} {S T : Finset (Fin d)} {p : Full n} {i : Fin d}

open Replicate Circuit Plane

theorem assemble (hi : i ∉ S) (hn : 0 < n i)
    (q : Fin (n i) → ℕ) (hs : ∑ j, q j = r) (hq : ∀ j, q j ≤ t)
    (h : ∀ j, ExistsAt p S (q j) k)
    (hc : t*((∑ j ∈ S, (n j-1))-1)+r+k ≤ ∏ j ∈ S, n j) :
    ExistsAt p (insert i S) r (n i*k) := by
  choose U F g hg he hk hh hf using h
  let _ : ∀ j, Fintype (U j) := F
  let _ : DecidableEq (Σ j, U j) := fun _ _ => Classical.propDecidable _
  have hu : ∑ j, union g j = r := by rw [union_total];simp_rw [he];exact hs
  refine ⟨(Σ j, U j),inferInstance,union g,fun j => hg _ _,hu,?_,?_,?_⟩
  · rw [Fintype.card_sigma]
    simpa using sum_le_sum (s:=univ) (fun j _ => hk j)
  · rw [Fintype.card_sigma,← hs]
    exact sum_lt_sum (fun j _ => (hh j).le)
      ⟨⟨0,hn⟩,mem_univ _,hh _⟩
  refine add_mode p hi Sigma.fst (fun j => hg _ _) (union_frame hf) ?_
  intro j
  have h₁ := sum_add_sum_compl (fiber (@Sigma.fst _ U) j) (union g)
  rw [union_one,he,hu] at h₁
  rw [demand,union_one,he,union_card]
  have h₂ := hk j
  let a := ∑ j ∈ S, (n j-1)
  have h₃ : q j*a ≤ t*(a-1) + q j := by
    refine le_trans (Nat.mul_le_mul_left _ (show a ≤ a-1+1 by omega)) ?_
    rw [Nat.mul_succ]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (hq _)) _
  unfold a at h₃
  have h₄ : (∑ w ∈ (fiber (@Sigma.fst _ U) j)ᶜ, union g w) = r-q j := by omega
  rw [h₄]
  omega

def roof (r n : ℕ) := r/n + if r%n=0 then 0 else 1

theorem grow (h : ExistsAt p S (roof r (n i)) k) (hi : i ∉ S) (hn : 0 < n i)
    (hr : 2 ≤ r/n i)
    (hc : roof r (n i)*((∑ j ∈ S, (n j-1))-1)+r+k ≤ ∏ j ∈ S, n j) :
    ExistsAt p (insert i S) r (n i*k) := by
  let f (j : Fin (n i)) := if j.val < r%n i then r/n i+1 else r/n i
  have hs : ∑ j, f j = r :=
    (EqualRows.count (Nat.mod_lt r hn).le f (fun _ => rfl)).trans
      ((Nat.add_comm ..).trans (Nat.mod_add_div ..))
  have he (j) : f j ≤ roof r (n i) := by unfold f roof;split_ifs <;> omega
  exact assemble hi hn f hs he (fun j => h.down (by unfold f;split <;> omega) (he j)) hc

end Twin

end RankCompetition.TR05.Jet
