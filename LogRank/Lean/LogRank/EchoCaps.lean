module

public import LogRank.EchoCentre

/-! A missed point of the common central region gives a large
strict halfspace in one fixed linear space of scores. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Echo

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture
variable {X Y Z E I : Type} {f : X → Y → Bool} {a b d h k m n r s t : ℕ}


variable [AddCommGroup E] [Module ℝ E]

def scores (u : Y → E) : ((E →ₗ[ℝ] ℝ) × ℝ) →ₗ[ℝ] (Y → ℝ) where
  toFun p y := p.1 (u y) - p.2
  map_add' p q := by funext y; simp; ring
  map_smul' a p := by funext y; simp [mul_sub]

theorem score_rank [FiniteDimensional ℝ E] (u : Y → E) :
    finrank ℝ (scores u).range ≤ finrank ℝ E+1 := by
  apply (scores u).finrank_range_le.trans
  rw [finrank_prod,finrank_linearMap,finrank_self,mul_one]

variable [Fintype Y] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
  [LocallyConvexSpace ℝ E] [T2Space E]

theorem cap {u : Y → E} {c : E} (hc : c ∈ deep u s)
    {B : Finset Y} (hb : c ∉ hull u B) :
    ∃ v ∈ (scores u).range, Fintype.card Y ≤ s*(univ.filter fun y => 0 < v y).card ∧
      ∀ j ∈ B, v j ≤ 0 := by
  have hh : IsClosed (hull u B) := (B.finite_toSet.image u).isClosed_convexHull ℝ
  obtain ⟨l,t,h₀,h₁⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ _) hh hb
  let v := fun j => l (u j) - t
  refine ⟨v,⟨(l.toLinearMap,t),rfl⟩,?_,fun j hj =>
    sub_nonpos.mpr (h₀ _ (subset_convexHull ℝ _ ⟨j,hj,rfl⟩)).le⟩
  by_contra! h
  let T := (univ.filter fun j => 0 < v j)ᶜ
  have ht : hull u T ⊆ {x | l x ≤ t} := by
    apply convexHull_min _ (convex_halfSpace_le l.toLinearMap.isLinear t)
    rintro _ ⟨j,hj,rfl⟩
    have hn : ¬0 < v j := fun hx => (mem_compl.mp hj) (mem_filter.mpr ⟨mem_univ _,hx⟩)
    exact sub_nonpos.mp (le_of_not_gt hn)
  exact (not_le.mpr h₁) (ht (hc _ h))

end LogRank.Echo
