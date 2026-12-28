module

public import StructureCompetition.SignedGluing.ScalarEndpoints

/-!
# Applying the local comparison on a regular compact neighborhood

SIGNED-GLUING.md §4. The compact sets may contain nonincident
coefficient pairs. The comparison itself is required only at the
actual weak data.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

theorem regular_rule {S : Set TrialSpace} (hs : IsCompact S) (hw : ∀ x ∈ S, window x) :
    ∃ K δ, SmallRule S K δ := by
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

def bothTests (B : Set Code) : Set TrialSpace :=
  (fun x : Code => x.1 false) '' B ∪ (fun x : Code => x.1 true) '' B

variable {B : Set Code} {z : Code}

theorem both_mem (hz : z ∈ B) (i : Bool) : z.1 i ∈ bothTests B := by
  cases i
  · exact Or.inl ⟨z,hz,rfl⟩
  exact Or.inr ⟨z,hz,rfl⟩

theorem both_rule (hB : IsCompact B) (hr : ∀ x ∈ B, ready x) :
    ∃ K δ, SmallRule (bothTests B) K δ := by
  have hs : IsCompact (bothTests B) :=
    (hB.image (by fun_prop : Continuous (fun x : Code => x.1 false))).union
      (hB.image (by fun_prop : Continuous (fun x : Code => x.1 true)))
  refine regular_rule hs ?_
  rintro _ (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)
  · exact (hr _ hx).1 false
  exact (hr _ hx).1 true

end
end StructureCompetition.SignedGluing
