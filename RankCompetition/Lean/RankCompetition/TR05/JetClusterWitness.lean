module

public import RankCompetition.TR05.JetClusterLocal
public import RankCompetition.TR05.JetClusterSend
public import RankCompetition.TR05.JetCircuitWitness

/-!
The cluster schedule realizes a full unaugmented partition in any three specified factors.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Cluster
open Circuit Polynomial RankCompetition.TR05.Group
variable {I T A B : Type} {a b c p N d r : ℕ}
open RankCompetition.TR05.Group.Block Plane
variable {n : Fin d → ℕ} {S : Finset (Fin d)} {m : ℕ}
    (B : Three S) [Fintype I] [Fintype T] {D : Plan I T}

theorem witness (p : Full n) (ha : 2 ≤ n B.x) (hab : n B.x ≤ n B.y)
    (e : I ≃ Fin (n B.z)) (H : D.Ready (n B.x) (n B.y) m) :
    ∃ f : Arrays D.n (Digit n S),
      m * (∑ i ∈ S, (n i - 1)) + Fintype.card T ≤
        finrank ℝ (columns (raw n S) H.pos f) := by
  obtain ⟨z,hz⟩ := H.combined ha hab
  let g (i : T) := ((Fintype.equivFin T i).val : ℝ)
  have hi : Function.Injective g := by
    intro i j he
    exact (Fintype.equivFin T).injective (Fin.ext (Nat.cast_injective (R:=ℝ) he))
  let a (t : ℝ) (i : T) := native B e (D.send g t i) (z i)
  let f := fun t => reducedRow D.n (a t)
  let W := fun t => (columns (raw n S) H.pos (f t)).map (readBand B p e)
  have hw : D.Carried g z W := fun t i =>
    Circuit.supply B p e H.pos (a t) i (D.send g t i) (z i) rfl
  obtain ⟨t,_,ht⟩ := choose_parameter W
  refine ⟨f t,?_⟩
  have h₁ := hz.trans ((hw.sum_le hi).trans ht)
  have he : Fintype.card I = n B.z := (Fintype.card_congr e).trans (Fintype.card_fin _)
  have h' : 0 < n B.z := Nat.zero_lt_of_lt (p B.z).isLt
  have h₂ : (∑ i ∈ S, (n i-1)) = Fintype.card I + (n B.x+n B.y-3) := by
    rw [(MaxAxis.three_dims n B).1]
    omega
  rw [h₂]
  exact h₁.trans (Submodule.finrank_map_le _ _)

theorem fit (p : Full n) (ha : 2 ≤ n B.x) (hab : n B.x ≤ n B.y)
    (hc : Fintype.card I = n B.z) (H : D.Ready (n B.x) (n B.y) m) :
    Attains (radialMask (chart p S)) D.n
      (m*(∑ i ∈ S, (n i-1)) + Fintype.card T) := by
  let e := Fintype.equivFinOfCardEq hc
  obtain ⟨f,hf⟩ := witness B p ha hab e H
  exact lifted p H.pos f hf

end Cluster

end RankCompetition.TR05.Jet
