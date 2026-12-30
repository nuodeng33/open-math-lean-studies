import ProfilesFuture

open Set StructureCompetition
open scoped Classical Topology
noncomputable section
namespace Profiles

variable {U I : Type} [TopologicalSpace U] [Fintype I]
variable {S : U → Set I} {u : U} {z : I → ℝ}

def picked (c : Island S) : U :=
  state (Classical.choose (stableComponentSet_nonempty (out S) c))

variable [TotallyDisconnectedSpace U]

omit [Fintype I] in
theorem fixed (c : Island S) {p : Data S}
    (hp : p ∈ stableComponentSet (out S) c) : state p = picked c := by
  have h := ((isConnected_stableComponentSet (out S) c).isPreconnected.image
    state (state_cont S).continuousOn).subsingleton
  exact h (Set.mem_image_of_mem state hp)
    (Set.mem_image_of_mem state (Classical.choose_spec (stableComponentSet_nonempty (out S) c)))

theorem cell_miss (c : Island S) {i : I} (h : i ∉ S (picked c)) :
    1 ≤ strategyErr (span S) c (unit i) := by
  rw [strategyErr_eq_infDist_S]
  apply (Metric.le_infDist ((stableComponentSet_nonempty (out S) c).image (out S))).mpr
  rintro _ ⟨x,hx,rfl⟩
  have k : i ∉ S (state x) := by rwa [fixed c hx]
  have w : out S x i = 0 := x.property i k
  have r := dist_le_pi_dist (unit i) (out S x) i
  rw [w,show unit i i = 1 by simp [unit],Real.dist_eq,sub_zero,abs_one] at r
  exact r

end Profiles
