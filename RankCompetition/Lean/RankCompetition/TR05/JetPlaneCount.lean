module

public import RankCompetition.TR05.JetCount
public import RankCompetition.TR05.JetPlaneFinish
public import RankCompetition.TR05.JetSingleStep

/-!
Exact integer tests for each of the remaining small equal formats.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Plane
open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
variable {d r a : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)}

def limit (d a : ℕ) := a^d/(1+d*(a-1))
def level (d a : ℕ) := whole (limit d a) a + 1

def ThreeTest (a k : ℕ) : Prop :=
  let m := a/2
  let t := whole k m + 1
  0 < m ∧ 2*m ≤ a ∧ t ≤ a ∧ t ≤ k ∧ k ≤ m*t ∧
    k-t ≤ (a-t)*(a-t) + t/2*((a-t)+(a-t))

def FourTest (a : ℕ) : Prop :=
  ThreeTest a (level 4 a) ∧ limit 4 a + level 4 a*(3*(a-1)-1) + 1 ≤ a^3

def FiveTest (a : ℕ) : Prop :=
  let k := whole (level 5 a) a + 1
  ThreeTest a k ∧ level 5 a ≤ a*k ∧ level 5 a + k*(3*(a-1)) ≤ a^3 ∧
    limit 5 a + level 5 a*(4*(a-1)-1) + 1 ≤ a^4

instance (a k : ℕ) : Decidable (ThreeTest a k) := by unfold ThreeTest; infer_instance
instance (a : ℕ) : Decidable (FourTest a) := by unfold FourTest; infer_instance
instance (a : ℕ) : Decidable (FiveTest a) := by unfold FiveTest; infer_instance

set_option maxHeartbeats 1000000 in
theorem small_four (ha : 5 ≤ a) (hb : a < 35) : FourTest a := by
  interval_cases a <;> decide

theorem small_five (ha : 5 ≤ a) (hb : a < 8) : FiveTest a := by
  interval_cases a <;> decide

theorem ordinary_three (p : Full n) (he : ∀ i, n i = a) (hs : S.card = 3)
    (h : ThreeTest a r) : Ordinary (chart p S) r := by
  obtain ⟨T⟩ := choose_three hs
  obtain ⟨hm,hc,ht,hk,hr,hs'⟩ := h
  refine T.fit p (m:=a/2) (t:=whole r (a/2)+1) hm ?_ ?_ ?_ hk hr ?_
  · rwa [he]
  · rwa [he]
  · rwa [he]
  rwa [he, he]

theorem ordinary_four (p : Full n) (he : ∀ i, n i = a) (hs : S.card = 4)
    (ha : 5 ≤ a) (h : FiveTest a) : Ordinary (chart p S) (level 5 a) := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
  have hcard : (S.erase i).card = 3 := by rw [card_erase_of_mem hi,hs]
  obtain ⟨ht,hr,hc,_⟩ := h
  have ho := ordinary_three p he hcard ht
  have hh := ordinary_step (r:=level 5 a) p (notMem_erase i S)
    (by rw [he]; omega) (by rwa [he]) ho (by simpa [he,hcard] using hc)
  rwa [insert_erase hi] at hh

end Plane

end RankCompetition.TR05.Jet
