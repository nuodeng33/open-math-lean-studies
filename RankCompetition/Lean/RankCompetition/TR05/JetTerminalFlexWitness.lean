module

public import RankCompetition.TR05.JetTerminalFlexLocal
public import RankCompetition.TR05.JetTerminalFlexCommon
public import RankCompetition.TR05.JetTerminalFlexCosts
public import RankCompetition.TR05.JetTerminalFlexAggregate
public import RankCompetition.TR05.JetCircuitWitness

/-!
Sum the rank differences at common parameters and lift to the actual tangent columns.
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
namespace Net
variable [Fintype I] {D : Net I}
open RankCompetition.TR05.Group.Block Plane
variable {n : Fin d → ℕ} {S : Finset (Fin d)} {m : ℕ}
    (T : Plane.Three S)

theorem Flexible.witness (p : Full n) (ha : 2 ≤ n T.x) (hab : n T.x ≤ n T.y)
    (e : I ≃ Fin (n T.z)) (H : D.Flexible (n T.x) (n T.y) m) :
    ∃ f : Arrays D.n (Digit n S),
      m * (∑ i ∈ S, (n i - 1)) + Fintype.card I ≤
        finrank ℝ (columns (raw n S) H.pos f) := by
  obtain ⟨z,hz⟩ := D.simultaneously
    (fun i => finrank ℝ (Board (↥(D.F i)) (Fin (n T.x)) (D.n i)) +
      D.charge (n T.x) (n T.y) i) (H.local_trial (by omega) (by omega))
  let path := fun t i => route (D.n i) i (D.f i) (D.F i) t
  let c (t : ℝ) (i : I) := native T e (path t i) (z i)
  let f := fun t => reducedRow D.n (c t)
  let W := fun t => (columns (raw n S) H.pos (f t)).map (readBand T p e)
  have hw : D.Streams z W :=
    fun i t => Circuit.supply T p e H.pos (c t) i (path t i) (z i) rfl
  obtain ⟨t,_,ht⟩ := choose_parameter W
  refine ⟨f t,?_⟩
  have h₀ := (sum_le_sum (s:=univ) (fun i _ => hz i)).trans (hw.aggregate H.own)
  rw [sum_add_distrib,H.sum_charge hab,add_comm] at h₀
  have h₁ := (Nat.le_of_add_le_add_right h₀).trans ht
  have he : Fintype.card I = n T.z := (Fintype.card_congr e).trans (Fintype.card_fin _)
  have h₂ : (∑ i ∈ S, (n i-1)) = Fintype.card I+(n T.x+n T.y-3) := by
    rw [(MaxAxis.three_dims n T).1]
    have := (p T.z).isLt
    omega
  rw [h₂]
  exact h₁.trans (Submodule.finrank_map_le _ _)

theorem Flexible.fit (p : Full n) (ha : 2 ≤ n T.x) (hab : n T.x ≤ n T.y)
    (hc : Fintype.card I = n T.z) (H : D.Flexible (n T.x) (n T.y) m) :
    Attains (radialMask (chart p S)) D.n
      (m*(∑ i ∈ S, (n i-1)) + Fintype.card I) := by
  obtain ⟨f,hf⟩ := Flexible.witness T p ha hab (Fintype.equivFinOfCardEq hc) H
  exact lifted p H.pos f hf

end Net

end Terminal

end RankCompetition.TR05.Jet
