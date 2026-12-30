import BalanceJoin
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace JointSlope
open Finset
noncomputable section

variable {I : Type*} [Fintype I] {E : I → I → Prop} {w s t m u : I → ℝ}
variable {T : Type*} {a b : T → I}

variable [Fintype T] [DecidableEq I]

theorem attainable (hp : bipolar (arc a b) s) (hw : ∑ i, w i = 1)
    (hm : stable (arc a b) (fun i => w i * s i)) :
    w ∈ convexHull ℝ (Set.range (atom s a b)) := by
  by_contra hn
  obtain ⟨f,d,hd,hl⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ _) ((Set.finite_range _).isCompact_convexHull ℝ).isClosed hn
  obtain ⟨u,hu⟩ := (dotProductEquiv ℝ I).surjective f.toLinearMap
  have h (v : I → ℝ) : (∑ i, v i * u i) = f v := by
    change v ⬝ᵥ u = _
    rw [dotProduct_comm]
    exact DFunLike.congr_fun hu v
  have hu' : ∀ i j, arc a b i j → bond s u i j ≤ d := by
    rintro _ _ ⟨e,rfl,rfl⟩
    rw [←readBond (a:=a) (b:=b) e u,h]
    exact (hd _ (subset_convexHull ℝ _ (Set.mem_range_self e))).le
  have hh := below hp hw hm hu'
  rw [h] at hh
  exact hl.not_ge hh

theorem mixture (hp : bipolar (arc a b) s) (hw : ∑ i, w i = 1)
    (hm : stable (arc a b) (fun i => w i * s i)) :
    ∃ r : T → ℝ, (∀ e, 0 ≤ r e) ∧ (∑ e, r e = 1) ∧ allocation s a b r = w := by
  classical
  have h := attainable hp hw hm
  rw [convexHull_range_eq_exists_affineCombination] at h
  obtain ⟨S,r,hr,hs,he⟩ := h
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hs] at he
  refine ⟨fun e => if e ∈ S then r e else 0,?_,?_,?_⟩
  · intro e
    change 0 ≤ if e ∈ S then r e else 0
    split
    · exact hr _ ‹e ∈ S›
    · exact le_rfl
  · simpa only [sum_ite_mem,univ_inter] using hs
  · simp only [allocation,ite_smul,zero_smul,sum_ite_mem,univ_inter]
    exact he

end
end JointSlope
