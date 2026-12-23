module

public import StructureCompetition.SignedGluing.OneTest

/-!
# A uniform rule for all sufficiently small tests

SIGNED-GLUING.md §2. The constants are fixed before the weak datum,
its sign, the tolerance and the approximating program are chosen.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

structure SmallRule (S : Set TrialSpace) (K δ : ℝ) : Prop where
  one : 1 ≤ K
  positive : 0 < δ
  short : δ ≤ 1
  eta : ∀ x ∈ S, ∀ P, TestPoint P x → |residue P| ≤ K
  use : ∀ x ∈ S, ∀ P, TestPoint P x → ∀ σ e, rhoFive σ x < e → e < δ →
    |shift P σ e| ≤ K*e ∧ (chosen P σ e).h ≠ 0 ∧
    ∃ z, overPrefix (chosen P σ e) z ∧ dist x z ≤ K * rate (residue P) e

theorem small_rule {S : Set TrialSpace} (hs : IsCompact S) (hg : ∀ x ∈ S, domain x) :
    ∃ K δ, SmallRule S K δ := by
  have hw (x : TrialSpace) (hx : x ∈ S) : window x := by
    obtain ⟨P,hP⟩ := hg x hx
    exact hP.regular
  obtain ⟨A,r,hA,hr,hw',hsub,hnear⟩ := window_enlarge hs hw
  obtain ⟨K,c⟩ := controlled_exists hA hw'
  obtain ⟨L,hL⟩ := c.restores hA
  have hk := c.one
  let M := max (2*K+1) (transportCost K L)
  have hm : 2*K+1 ≤ M := le_max_left _ _
  have hm' : K ≤ M := by linarith only [hm,hk]
  refine ⟨M,min r (cutoff K),hk.trans hm',lt_min hr (cutoff_pos hk),
    (min_le_right ..).trans (cutoff_le hk),?_,?_⟩
  · intro x hx P hp
    rw [← hp.recover]
    exact (c.eta _ (hsub hx)).trans hm'
  intro x hx P hp σ e he ht
  obtain ⟨y,hy,hd⟩ := (Metric.infDist_lt_iff (signed_nonempty σ)).mp he
  obtain ⟨hr',hk'⟩ := lt_min_iff.mp ht
  obtain ⟨ha,hb,z,hz,hc⟩ := c.one_test hL (hsub hx) (hnear x hx y (hd.trans hr')) hp hy hd hk'
  have he' := (dist_nonneg.trans_lt hd).le
  exact ⟨ha.trans (mul_le_mul_of_nonneg_right hm he'),hb,z,hz,
    hc.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (rate_nonneg _ he'))⟩

end
end StructureCompetition.SignedGluing
