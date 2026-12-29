module

public import RankCompetition.TR05.JetCopiesMargin
public import RankCompetition.TR05.JetCopiesExtend
public import RankCompetition.TR05.JetDuoWitness

/-!
A three-factor full frame with explicit cost for the other factors.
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

open Plane

theorem core (p : Full n) (hn : ∀ j, 2 ≤ n j) (B : Three S)
    (hx : n B.x ≤ n B.y) (hy : n B.y ≤ n B.z)
    (hw : let a := n B.x; let b := n B.y; let c := n B.z
          4*(a+b-2) ≤ (a*b*c/(a+b+c-2)/c-2)^2) :
    24*(n B.z)^2 ≤ ∏ j ∈ S, n j ∧
    ExistsAt p S ((∏ j ∈ S, n j)/((∑ j ∈ S, (n j-1))+1)) (2*n B.z) := by
  have ha := hn B.x
  obtain ⟨he,hf⟩ := MaxAxis.three_dims n B
  have h₀ : (∑ j ∈ S, (n j-1))+1 = n B.x+n B.y+n B.z-2 := by rw [he]; omega
  have h := Duo.automatic ha hx hy (Nat.div_mul_le_self _ _) hw
  rw [hf,h₀]
  refine ⟨forced ha hx hy (Nat.div_mul_le_self _ _) h,?_⟩
  obtain ⟨I,U,D,hc,H⟩ := h.fill
  refine ⟨Duo.Key I,inferInstance,D.len,H.pos_len,H.sum_len,?_,H.few,?_⟩
  · simp only [Duo.Key,Fintype.card_prod,Fintype.card_bool,hc,mul_comm]
    exact le_rfl
  rw [frame_iff _ H.pos_len,H.sum_len,card_coord]
  exact Duo.fit B p ha hx hc H

theorem room (i : Fin d) (hh : (∑ j ∈ S, (n j-1))+1 ≤ 3*n i)
    (hl : (∑ j ∈ Sᶜ, (n j-1)) ≤ n i)
    (hm : 24*(n i)^2 ≤ ∏ j ∈ S, n j) :
    (1+∑ j, (n j-1))*((∑ j, (n j-1))+2*n i) ≤ ∏ j ∈ S, n j := by
  rw [← sum_add_sum_compl S (fun j => n j-1)]
  exact (Nat.mul_le_mul (by omega : 1+((∑ j ∈ S, (n j-1))+∑ j ∈ Sᶜ, (n j-1)) ≤ 4*n i)
    (by omega : (∑ j ∈ S, (n j-1))+(∑ j ∈ Sᶜ, (n j-1))+2*n i ≤ 6*n i)).trans
    ((show 4*n i*(6*n i) = 24*(n i)^2 by ring).le.trans hm)

end Replicate

end RankCompetition.TR05.Jet
