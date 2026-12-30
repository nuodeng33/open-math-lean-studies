import KSFullPointMissCardinality

namespace KSPointMiss
open CategoryTheory KSEraseSources KSProductEnd
open scoped Matrix Manifold ContDiff
noncomputable section

open KSOctet (space)
open KSVisibleProduct (subset)
open KSPointPlan (source count)
open KSJointCuts (stalk)
open KSReceipt (Tables)
open KSTag (actual Selection)
open KSFragment (cell)
open KSPointUpper (agrees Arrow)
open scoped KSTag Classical KSOctet KSRealStalk KSSlit KSJointCuts
variable {J : Type} [Fintype J] (probe : J → space) (D : Tables)

def witness : Selection := fun p u => decide ((⟨p,u⟩:Index) ∈ lost probe)

theorem selected (p : KSGrid.Node) (u : actual p) :
    witness probe p u=true ↔ (⟨p,u⟩:Index) ∈ lost probe := decide_eq_true_iff

theorem outside (p : KSGrid.Node) (e : p≠source) (u : actual p) :
    witness probe p u=false := by
  unfold witness
  exact decide_eq_false (fun h => e (atSource probe ⟨p,u⟩ h))

theorem proper (t : (missed probe).Nonempty) : KSTag.proper (witness probe) := by
  obtain ⟨u,h⟩ := t
  let v : actual (0,0) := KSTag.index _ (KSGrid.tag _ ((0,0,0),(0,0,0)))
  exact ⟨⟨source,u,(selected probe source u).mpr ((exactly probe u).mpr h)⟩,
    ⟨(0,0),v,outside probe _ (by decide) v⟩⟩

theorem tally :
    ∑ u : actual source, (KSGrid.bit (witness probe source u) : ℚ) =
      ((missed probe).card : ℚ) := by
  calc
    _ = ∑ u : Sources, if u ∈ missed probe then (1:ℚ) else 0 := by
      apply Finset.sum_congr rfl
      intro u _
      by_cases h : u ∈ missed probe
      · rw [(selected probe source u).mpr ((exactly probe u).mpr h),ite_eq_left h]
        norm_num [KSGrid.bit]
      have v : witness probe source u=false := Bool.eq_false_iff.mpr
        (fun w => h ((exactly probe u).mp ((selected probe source u).mp w)))
      rw [v,ite_eq_right h]
      norm_num [KSGrid.bit]
    _ = _ := by rw [←Finset.sum_filter];simp

theorem otherWeight (i j : KSOuter.Vertex) (h : (i,j)≠source) :
    ((NineTable.tangentSum i j:ℚ) / Nat.card (actual (i,j))) *
      (∑ u : actual (i,j), (KSGrid.bit (witness probe (i,j) u):ℚ))=0 := by
  simp [outside probe _ h,KSGrid.bit]

end
end KSPointMiss