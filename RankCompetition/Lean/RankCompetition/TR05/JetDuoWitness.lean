module

public import RankCompetition.TR05.JetDuoVisible
public import RankCompetition.TR05.JetCircuitWitness

/-!
Realize a paired allocation in the original three factors and in their normalized chart.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Duo
open RankCompetition.TR05.Group Polynomial Circuit
variable {I A B : Type} {s d r a b : ℕ}

open RankCompetition.TR05.Group.Block Plane
variable {n : Fin d → ℕ} {S : Finset (Fin d)} {m : ℕ}
    (T : Three S) [Fintype I] {D : Data I}

theorem witness (p : Full n) (ha : 2 ≤ n T.x) (hab : n T.x ≤ n T.y)
    (e : I ≃ Fin (n T.z)) (H : D.Valid (n T.x) (n T.y) m) :
    ∃ f : Arrays D.len (Digit n S),
      m * (∑ i ∈ S, (n i - 1)) + Fintype.card (Key I) ≤
        finrank ℝ (columns (raw n S) H.pos_len f) := by
  obtain ⟨z,hz⟩ := D.combined H ha hab
  let a (t : ℝ) (i : Key I) := native T e (D.route t i) (z i)
  let f := fun t => reducedRow D.len (a t)
  let W := fun t => (columns (raw n S) H.pos_len (f t)).map (readBand T p e)
  have hw : D.Carried z W := fun t i =>
    Circuit.supply T p e H.pos_len (a t) i (D.route t i) (z i) rfl
  obtain ⟨t,_,ht⟩ := choose_parameter W
  refine ⟨f t,?_⟩
  have h₁ := hz.trans (hw.sum_le.trans ht)
  have he : Fintype.card I = n T.z := (Fintype.card_congr e).trans (Fintype.card_fin _)
  have h' : 0 < n T.z := Nat.zero_lt_of_lt (p T.z).isLt
  have h₂ : (∑ i ∈ S, (n i-1)) = Fintype.card I + (n T.x+n T.y-3) := by
    rw [(MaxAxis.three_dims n T).1]
    omega
  rw [h₂]
  exact h₁.trans (Submodule.finrank_map_le _ _)

theorem fit (p : Full n) (ha : 2 ≤ n T.x) (hab : n T.x ≤ n T.y)
    (hc : Fintype.card I = n T.z) (H : D.Valid (n T.x) (n T.y) m) :
    Attains (radialMask (chart p S)) D.len
      (m*(∑ i ∈ S, (n i-1)) + Fintype.card (Key I)) := by
  let e := Fintype.equivFinOfCardEq hc
  obtain ⟨f,hf⟩ := witness T p ha hab e H
  exact lifted p H.pos_len f hf

end Duo

end RankCompetition.TR05.Jet
