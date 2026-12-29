module

public import RankCompetition.TR05.JetCopiesTriple
public import RankCompetition.TR05.JetDuoShiftProduce

/-!
Core for any order with two long axes and one shorter axis.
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

theorem of_pair (p : Full n) (hn : ∀ j, 2 ≤ n j) (B : Three S)
    (hx : n B.x ≤ n B.y)
    (hw : Duo.Allocated (n B.x) (n B.y) (n B.z)
      (n B.x*n B.y*n B.z/(n B.x+n B.y+n B.z-2))) :
    ExistsAt p S ((∏ j ∈ S, n j)/((∑ j ∈ S, (n j-1))+1)) (2*n B.z) := by
  have ha := hn B.x
  have hc' := hn B.z
  obtain ⟨he,hf⟩ := MaxAxis.three_dims n B
  have h₀ : (∑ j ∈ S, (n j-1))+1 = n B.x+n B.y+n B.z-2 := by rw [he]; omega
  rw [hf,h₀]
  obtain ⟨I,U,D,hc,H⟩ := hw
  refine ⟨Duo.Key I,inferInstance,D.len,H.pos_len,H.sum_len,?_,H.few,?_⟩
  · simp only [Duo.Key,Fintype.card_prod,Fintype.card_bool,hc,mul_comm]
    exact le_rfl
  rw [frame_iff _ H.pos_len,H.sum_len,card_coord]
  exact Duo.fit B p ha hx hc H

theorem pair_volume {a b c : ℕ} (hca : 8*c ≤ a) (hab : a ≤ b) (hn : b+18 ≤ a+c) :
    16*b^2 ≤ a*b*c := by
  have hc : 18 ≤ c := by omega
  have h : 16*b ≤ a*c := by
    have hx := Nat.mul_le_mul_left a hc
    omega
  rw [sq,← mul_assoc,mul_right_comm a b c]
  exact Nat.mul_le_mul_right _ h

theorem two_long (p : Full n) (hn : ∀ j, 2 ≤ n j) (B : Three S)
    (hx : 8*n B.z ≤ n B.x) (hy : n B.x ≤ n B.y)
    (hz : n B.y+18 ≤ n B.x+n B.z) (hl : 160 ≤ n B.x) :
    16*(n B.y)^2 ≤ ∏ j ∈ S, n j ∧
    ExistsAt p S ((∏ j ∈ S, n j)/((∑ j ∈ S, (n j-1))+1)) (2*n B.z) := by
  have ha : 3 ≤ n B.z := by omega
  refine ⟨?_,of_pair p hn B hy (Duo.balanced ha hx hy hz hl).fill⟩
  rw [(MaxAxis.three_dims n B).2]
  exact pair_volume hx hy hz

end Replicate

end RankCompetition.TR05.Jet
