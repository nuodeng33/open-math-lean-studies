module

public import LogRank.RigidPriceGrowth

/-! A column and its complement put the constant vector in the
bit span, preventing the sign rank from exceeding the bit rank. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Layers

open Matrix LogRankConjecture

variable {X Y : Type} {f : X → Y → Bool} {y z : Y}

theorem opposite_rank [Fintype X]
    (h : (Paths.signed f).col y = -(Paths.signed f).col z) :
    (Paths.signed f).rank ≤ (commMatrix f).rank := by
  let V := Submodule.span ℝ (Set.range (commMatrix f).col)
  have hc (j : Y) : (commMatrix f).col j ∈ V := Submodule.subset_span (Set.mem_range_self _)
  have hs : (commMatrix f).col y + (commMatrix f).col z = 1 := by
    ext x
    have ht : Paths.signed f x y = -Paths.signed f x z := congrFun h x
    cases hy : f x y <;> cases hz : f x z <;>
      norm_num [Paths.signed,hy,hz] at ht <;> norm_num [commMatrix,hy,hz]
  have h₁ : (1 : X → ℝ) ∈ V := hs ▸ V.add_mem (hc y) (hc z)
  rw [← finrank_span_range_col,← finrank_span_range_col]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  have he : (Paths.signed f).col j = 1 - (2:ℝ) • (commMatrix f).col j := by
    ext x
    cases hj : f x j <;> norm_num [Paths.signed,commMatrix,hj]
  rw [he]
  exact V.sub_mem h₁ (V.smul_mem _ (hc j))

theorem bit_eq (h : (Paths.signed f).col y = (Paths.signed f).col z) (x : X) :
    f x y = f x z := by
  have ht := congrFun h x
  cases hy : f x y <;> cases hz : f x z <;> norm_num [Paths.signed,hy,hz] at ht <;> rfl

end LogRank.Layers
