import KSFullPointMissWeight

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

def alternative : Arrow := erase fineParts (lost probe) (arrow D)

theorem start : initial fineParts (lost probe) (arrow D) := by
  intro x t y
  by_contra h
  have k := grade D y x h
  rw [atSource probe x t,KSPointPlan.minimum] at k
  omega

theorem legal : admissible (alternative probe D) := by
  refine ⟨preserves fineParts (lost probe) (arrow D) (start probe D) (nil D),?_⟩
  intro x y e
  unfold alternative at e
  by_cases w : x ∈ lost probe
  · exact (e (silent fineParts (lost probe) (arrow D) _ w _)).elim
  rw [lateral _ _ _ _ w] at e
  exact grade D _ _ e

theorem hidden : agrees probe (arrow D) (alternative probe D) := by
  intro j
  apply unchanged fineParts (lost probe) (stalk (probe j)) _ (arrow D)
  intro x t
  obtain ⟨u,w,rfl⟩ := Finset.mem_map.mp t
  exact (KSJointCuts.vanishes source u (probe j)).mpr ((membership probe u).mp w j)

theorem cut : respects (alternative probe D) (witness probe) := by
  intro p q u v a t
  have e := (selected probe p u).mp t
  exact (a (silent fineParts (lost probe) (arrow D) _ e _)).elim

theorem fails (h : (missed probe).Nonempty) : ¬ stableTest (alternative probe D) := by
  intro t
  have c := t (witness probe) (proper probe h) (cut probe D)
  rw [weight] at c
  exact (not_lt_of_ge (by positivity)) c

end
end KSPointMiss