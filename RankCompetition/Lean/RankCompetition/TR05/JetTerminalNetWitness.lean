module

public import RankCompetition.TR05.JetTerminalNetLocal
public import RankCompetition.TR05.JetTerminalNetCosts
public import RankCompetition.TR05.JetTerminalNetDeliver
public import RankCompetition.TR05.JetTerminalNetTogether
public import RankCompetition.TR05.JetCircuitWitness

/-!
Realize a collection of primary receivers at the common seeds and recover the homogeneous jet witness.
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
variable [Fintype I] {D : Net I} {z : I → Seed A B} {W : ℝ → Bands I A B}

theorem Streams.rank [Fintype A] [Fintype B] (h : D.Streams z W) (H : D.Valid a b r)
    (hab : a≤b) (hz : ∀ i, front (D.test i z) = ⊤ ∧
      finrank ℝ (Board (↥(D.F i)) A (D.n i)) + D.bill a b i ≤ finrank ℝ (D.test i z)) :
    r*(Fintype.card I+(a+b-3))+Fintype.card I ≤ finrank ℝ (special W) := by
  have hf (i) : front (D.test i z) = ⊤ := (hz i).1
  have hj : ∑ j, finrank ℝ (shown W j) ≤ finrank ℝ (special W) :=
    separate_rows (shown W) _ (fun _ => le_rfl)
  rw [← Equiv.sum_comp D.f (fun j => finrank ℝ (shown W j))] at hj
  rw [← H.sum_bill hab]
  refine le_trans (sum_le_sum (fun i _ => ?_)) hj
  have ht := (hz i).2
  rw [balance,hf i,finrank_top] at ht
  exact (Nat.le_of_add_le_add_left ht).trans (Submodule.finrank_mono (h.second H hf i))

open RankCompetition.TR05.Group.Block Plane
variable {n : Fin d → ℕ} {S : Finset (Fin d)} {m : ℕ}
    (T : Plane.Three S)

theorem witness (p : Full n) (ha : 2 ≤ n T.x) (hab : n T.x ≤ n T.y)
    (e : I ≃ Fin (n T.z)) (H : D.Valid (n T.x) (n T.y) m) :
    ∃ f : Arrays D.n (Digit n S),
      m * (∑ i ∈ S, (n i - 1)) + Fintype.card I ≤
        finrank ℝ (columns (raw n S) H.pos f) := by
  obtain ⟨z,hz⟩ := together D _ (H.local_trial (by omega) (by omega))
  let path := fun t i => route (D.n i) i (D.f i) (D.F i) t
  let c (t : ℝ) (i : I) := native T e (path t i) (z i)
  let f := fun t => reducedRow D.n (c t)
  let W := fun t => (columns (raw n S) H.pos (f t)).map (readBand T p e)
  have hw : D.Streams z W :=
    fun i t => Circuit.supply T p e H.pos (c t) i (path t i) (z i) rfl
  obtain ⟨t,_,ht⟩ := choose_parameter W
  refine ⟨f t,?_⟩
  have h₁ := (hw.rank H hab hz).trans ht
  have he : Fintype.card I = n T.z := (Fintype.card_congr e).trans (Fintype.card_fin _)
  have h₂ : (∑ i ∈ S, (n i-1)) = Fintype.card I+(n T.x+n T.y-3) := by
    rw [(MaxAxis.three_dims n T).1]
    have := (p T.z).isLt
    omega
  rw [h₂]
  exact h₁.trans (Submodule.finrank_map_le _ _)

theorem fit (p : Full n) (ha : 2 ≤ n T.x) (hab : n T.x ≤ n T.y)
    (hc : Fintype.card I = n T.z) (H : D.Valid (n T.x) (n T.y) m) :
    Attains (radialMask (chart p S)) D.n
      (m*(∑ i ∈ S, (n i-1)) + Fintype.card I) := by
  obtain ⟨f,hf⟩ := witness T p ha hab (Fintype.equivFinOfCardEq hc) H
  exact lifted p H.pos f hf

end Net

end Terminal

end RankCompetition.TR05.Jet
