module

public import RankCompetition.TR05.JetTerminalSum
public import RankCompetition.TR05.JetTerminalTogether
public import RankCompetition.TR05.JetCircuitWitness

/-!
Obtain the full homogeneous jet rank, then pass to the prescribed affine chart.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Terminal
open Circuit Polynomial RankCompetition.TR05.Group
variable {I A B : Type} {N u k L a b d r : ℕ}
open RankCompetition.TR05.Group.Block Plane
variable {n : Fin d → ℕ} {S : Finset (Fin d)} {m : ℕ}
    (T : Plane.Three S) [Fintype I] {D : Cycle I}

theorem witness (p : Full n) (ha : 2 ≤ n T.x) (hab : n T.x ≤ n T.y)
    (e : I ≃ Fin (n T.z)) (H : D.Valid (n T.x) (n T.y) m) :
    ∃ f : Arrays D.n (Digit n S),
      m * (∑ i ∈ S, (n i - 1)) + Fintype.card I ≤
        finrank ℝ (columns (raw n S) H.pos f) := by
  obtain ⟨z,hz⟩ := together D _ _ (H.local_trial hab)
  let path := fun t i => route (D.n i) i (D.last i) {D.f i} t
  let c (t : ℝ) (i : I) := native T e (path t i) (z i)
  let f := fun t => reducedRow D.n (c t)
  let W := fun t => (columns (raw n S) H.pos (f t)).map (readBand T p e)
  have hw : D.Streams z W :=
    fun i t => Circuit.supply T p e H.pos (c t) i (path t i) (z i) rfl
  obtain ⟨t,_,ht⟩ := choose_parameter W
  refine ⟨f t,?_⟩
  have h₁ := (hw.rank H hab hz).trans ht
  have he : Fintype.card I = n T.z := (Fintype.card_congr e).trans (Fintype.card_fin _)
  have h₂ : (∑ i ∈ S, (n i-1)) = n T.x+n T.y := by
    rw [(MaxAxis.three_dims n T).1]
    have := H.card
    omega
  rw [h₂]
  exact h₁.trans (Submodule.finrank_map_le _ _)

theorem fit (p : Full n) (ha : 2 ≤ n T.x) (hab : n T.x ≤ n T.y)
    (hc : Fintype.card I = n T.z) (H : D.Valid (n T.x) (n T.y) m) :
    Attains (radialMask (chart p S)) D.n
      (m*(∑ i ∈ S, (n i-1)) + Fintype.card I) := by
  obtain ⟨f,hf⟩ := witness T p ha hab (Fintype.equivFinOfCardEq hc) H
  exact lifted p H.pos f hf

end Terminal

end RankCompetition.TR05.Jet
