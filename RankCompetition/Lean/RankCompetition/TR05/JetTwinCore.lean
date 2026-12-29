module

public import RankCompetition.TR05.JetTwinRoute
public import RankCompetition.TR05.JetTwinWide
public import RankCompetition.TR05.JetCopiesPair

/-!
Two equal long factors. The two constructions have different counts of blocks.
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

theorem tiny_core (p : Full n) (hn : ∀ j, 2 ≤ n j) (B : Three S)
    (he : n B.x = n B.y) (ht : n B.z ≤ 17) (hl : 2048 ≤ n B.y) :
    ExistsAt p S (n B.y*n B.y*n B.z/(n B.y+n B.y+n B.z-2)) (n B.z) := by
  have ha := hn B.z
  have hs := Nat.mul_le_mul ht (Nat.pow_le_pow_left (by omega : n B.z-2 ≤ 15) 2)
  obtain ⟨L,H,hL⟩ := equal_tail ha (by omega : n B.z+8 ≤ n B.y) (by omega)
  have hm : Fintype.card L.Labels = n B.z := by rw [Layout.label_count];simp [Layout.multiplicity,hL]
  refine ⟨L.Labels,inferInstance,L.width,H.width_pos,H.width_add,hm.le,?_,?_⟩
  · rw [Layout.label_count]
    exact H.fewer
  rw [frame_iff _ H.width_pos,H.width_add,card_coord]
  have HH : L.Valid (n B.x) (n B.y) (n B.y*n B.y*n B.z/(n B.y+n B.y+n B.z-2)) := by rw [he];exact H
  exact schedule_fit B p (hn _) he.le (Fintype.card_fin _) HH

theorem main_core (p : Full n) (hn : ∀ j, 2 ≤ n j) (B : Three S)
    (he : n B.x = n B.y) (ht : 18 ≤ n B.z) (hw : n B.z ≤ n B.y)
    (hl : 224 ≤ n B.y) :
    ExistsAt p S ((∏ j ∈ S, n j)/((∑ j ∈ S, (n j-1))+1)) (2*n B.z) := by
  apply Replicate.of_pair p hn B he.le
  rw [he]
  exact all_pairs ht hw hl

end Twin

end RankCompetition.TR05.Jet
