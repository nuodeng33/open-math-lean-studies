module

public import RankCompetition.TR05.JetTwinUse

/-!
In 12 by 12 by 6 take five blocks of total length 27. The sixth, auxiliary singleton is discarded.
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

def six : Layout (Fin 6) where
  s i := if i.val=5 then 1 else if i.val=0 ∨ i.val=2 then 6 else 5
  extra _ := false
  bypass i := i.val == 1
  main := EqualRows.rotation 6 1 (by decide)
  side _ := 5

theorem ok_six : six.Valid 12 12 28 := by
  constructor
  · decide +kernel
  · intro i; simp [six]
  · decide +kernel
  · decide +kernel
  · exact EqualRows.rotate_ne (by decide) (by decide)
  · unfold Layout.marked;decide +kernel
  · unfold Layout.marked;decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold Layout.marked;decide +kernel

theorem trim_six (B : Three S)
    (he : n B.x = 12) (hf : n B.y = 12) (hz : n B.z = 6) :
    ExistsAt p S 27 5 := by
  have h : six.Valid (n B.x) (n B.y) 28 := by rw [he,hf];exact ok_six
  have hh := schedule_fit B p (by omega) (by omega) ((Fintype.card_fin _).trans hz.symm) h
  have hw : FullFrame (chart p S) six.width := by
    rw [frame_iff _ h.width_pos,card_coord,h.width_add]
    exact hh
  let e : Fin 5 ↪ six.Labels := ⟨fun i => .inl i.castSucc,
    fun _ _ hi => Fin.castSucc_injective _ (Sum.inl.inj hi)⟩
  let w := fun i : Fin 5 => six.width (e i)
  have hs : ∑ i, w i = 27 := by unfold w e;decide +kernel
  exact ⟨Fin 5,inferInstance,w,fun i => h.width_pos _,hs,(Fintype.card_fin _).le,
    by simp,hw.restrict e (fun _ => le_rfl)⟩

end Twin

end RankCompetition.TR05.Jet
