module

public import RankCompetition.TR05.JetPlaneFinish
public import RankCompetition.TR05.JetMaxRoom
public import RankCompetition.TR05.JetOrdinary

/-!
Permute the three factors in the paired test, and recover the ordinary conclusion in the original chart.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
namespace MaxAxis
open Plane
variable {d N r m : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)}

def flip12 (T : Three S) : Three S :=
  ⟨T.y,T.x,T.z,T.xy.symm,T.yz,T.xz,T.all.trans (by ext; simp [or_left_comm])⟩

def flip23 (T : Three S) : Three S :=
  ⟨T.x,T.z,T.y,T.xz,T.xy,T.yz.symm,T.all.trans (by ext; simp [or_comm])⟩

theorem order (n : Fin d → ℕ) (hs : S.card = 3) :
    ∃ T : Three S, n T.x ≤ n T.y ∧ n T.y ≤ n T.z := by
  obtain ⟨A⟩ := choose_three hs
  obtain ⟨B,hb⟩ : ∃ B : Three S, n B.x ≤ n B.y := by
    rcases le_total (n A.x) (n A.y) with h|h
    · exact ⟨A,h⟩
    exact ⟨flip12 A,h⟩
  rcases le_total (n B.y) (n B.z) with h|h
  · exact ⟨B,hb,h⟩
  rcases le_total (n B.x) (n B.z) with k|k
  · exact ⟨flip23 B,k,h⟩
  exact ⟨flip12 (flip23 B),k,hb⟩

theorem three_dims (n : Fin d → ℕ) (T : Three S) :
    (∑ i ∈ S, (n i-1)) = (n T.x-1)+(n T.y-1)+(n T.z-1) ∧
      (∏ i ∈ S, n i) = n T.x * n T.y * n T.z := by
  rw [← Finset.sum_attach,← Finset.prod_attach]
  simp [attach_eq_univ, T.all,T.xy,T.xz,T.yz,add_assoc,mul_assoc]

theorem from_ready (p : Full n) (hn : ∀ i, 2 ≤ n i) (T : Three S)
    (h : ∃ t, Ready (n T.x) (n T.y) (n T.z) r t) :
    Ordinary (chart p S) r := by
  obtain ⟨t,ha,hb,hr,hs⟩ := h
  have hx := hn T.z
  have hc : max t r ≤ n T.z/2*t :=
    max_le ((Nat.one_mul t).symm.le.trans (Nat.mul_le_mul_right t (by omega))) hr
  exact (T.fit p (by omega) (by omega) ha hb (le_max_left t r) hc (by omega)).down
    (le_max_right t r)

theorem three_ordinary (p : Full n) (hn : ∀ i, 2 ≤ n i) (T : Three S)
    (h : Choice (n T.x) (n T.y) (n T.z) r) :
    Ordinary (chart p S) r := by
  rcases h with h|h|h
  · exact from_ready p hn T h
  · exact from_ready p hn (flip23 (flip12 T)) h
  exact from_ready p hn (flip23 T) h

end MaxAxis

end RankCompetition.TR05.Jet
