module

public import RankCompetition.TR05.JetCircuitLengths
public import RankCompetition.TR05.JetMaxOrder

/-!
A valid allocation lifts to a full partition with an explicit homogeneous rank witness.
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

open RankCompetition.TR05.Group.Block Plane
variable {n : Fin d → ℕ} {S : Finset (Fin d)} {m : ℕ}
    (T : Three S) [Fintype I] {L : Layout I}

theorem schedule_witness (p : Full n) (ha : 2 ≤ n T.x) (hab : n T.x ≤ n T.y)
    (e : I ≃ Fin (n T.z)) (H : L.Valid (n T.x) (n T.y) m) :
    ∃ f : Arrays L.width (Digit n S),
      m * (∑ i ∈ S, (n i - 1)) + Fintype.card L.Labels ≤
        finrank ℝ (columns (raw n S) H.width_pos f) := by
  obtain ⟨z,hz⟩ := L.simultaneous H (by omega) (by omega) hab
  let f := fun t => reducedRow L.width (Layout.physical T e z L t)
  let W := fun t => (columns (raw n S) H.width_pos (f t)).map (readBand T p e)
  have hw : L.Sent z W := Layout.actual (H:=H) (T:=T) (e:=e) (z:=z) p
  obtain ⟨t,_,ht⟩ := choose_parameter W
  refine ⟨f t,?_⟩
  have h₁ := (sum_le_sum (s:=univ) (fun j _ => hz j)).trans (hw.sum_le.trans ht)
  rw [Layout.total H hab,← Layout.label_count] at h₁
  have he : Fintype.card I = n T.z := (Fintype.card_congr e).trans (Fintype.card_fin _)
  have h' : 0 < n T.z := Nat.zero_lt_of_lt (p T.z).isLt
  have h₂ : (∑ i ∈ S, (n i-1)) = Fintype.card I + (n T.x+n T.y-3) := by
    rw [(MaxAxis.three_dims n T).1]
    omega
  rw [h₂]
  exact h₁.trans (Submodule.finrank_map_le _ _)

theorem schedule_fit (p : Full n) (ha : 2 ≤ n T.x) (hab : n T.x ≤ n T.y)
    (hc : Fintype.card I = n T.z) (H : L.Valid (n T.x) (n T.y) m) :
    Attains (radialMask (chart p S)) L.width
      (m*(∑ i ∈ S, (n i-1)) + Fintype.card L.Labels) := by
  let e := Fintype.equivFinOfCardEq hc
  obtain ⟨f,hf⟩ := schedule_witness T p ha hab e H
  exact lifted p H.width_pos f hf

end Circuit

end RankCompetition.TR05.Jet
