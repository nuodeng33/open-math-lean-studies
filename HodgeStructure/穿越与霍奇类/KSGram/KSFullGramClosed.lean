import KSFullGramProducts

namespace KSGram
open KSFull KSClifford Finset
open scoped Matrix
noncomputable section

variable {u v w z : V6} {U : Submodule ℝ V6}

theorem positiveTest {p : M ℝ → Prop} (f : Fourth →ₗ[ℝ] ℝ)
    (e : ∀ X, p X → f (sq4 X) ≤ 0) {q : Fourth} (t : 0 < f q) :
    q ∉ closure (positive p) := by
  have h : closure (positive p) ⊆ {x | f x ≤ 0} := by
    apply closure_minimal _ (isClosed_le f.continuous_of_finiteDimensional continuous_const)
    rintro T ⟨I,inst,F,c,k,s,rfl⟩
    change f (∑ i, c i • sq4 (F i)) ≤ 0
    rw [map_sum]
    apply sum_nonpos
    intro i _
    rw [map_smul,smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (s i) (e _ (k i))
  intro a
  exact t.not_ge (h a)

theorem Ortho.positiveFixed (o : Ortho u v) :
    zL ℝ ∈ positive (fixed (pairSpace u v)) :=
  ⟨Positions,inferInstance,pieces u v,fun i => (weights i:ℝ),
   fun i => (o.unrestricted.1 i).restrict,fun _ => Nat.cast_nonneg _,o.decomposition.symm⟩

theorem Ortho.positiveAll (o : Ortho u v) :
    zL ℝ ∈ positive (over (pairSpace u v)) :=
  ⟨Positions,inferInstance,pieces u v,fun i => (weights i:ℝ),
   o.unrestricted.1,fun _ => Nat.cast_nonneg _,o.decomposition.symm⟩

theorem Triple.notEvenLimit (t : Triple u v w) (a : u ∈ U) (b : v ∈ U) (c : w ∈ U) :
    zL ℝ ∉ closure (positive (fixed U)) := by
  apply positiveTest (gap (mixed u v) A)
  · intro X h
    rw [t.ordinary a b c h]
    exact neg_nonpos.mpr (sq_nonneg _)
  rw [t.toOrtho.gapExact]
  norm_num

theorem Triple.productsOnly (t : Triple u v w) :
    zL ℝ ∈ products (fixed (triSpace u v w)) ∧
    zL ℝ ∉ closure (positive (fixed (triSpace u v w))) := by
  constructor
  · rw [productsEq (fixedAdd _),←t.shiftCost]
    exact sumInto t.commonShifted _
  apply t.notEvenLimit
  all_goals apply Submodule.subset_span; simp

theorem noProductLimit {p : M ℝ → Prop} (h : zL ℝ ∉ products p) :
    zL ℝ ∉ closure (products p : Set Fourth) := by
  rwa [(products p).isClosed_of_finiteDimensional.closure_eq]

theorem Triple.fullBreak (t : Triple u v w) :
    zL ℝ ∉ closure (products (over (triSpace u v w)) : Set Fourth) := by
  apply noProductLimit
  rw [productsEq (overAdd _)]
  exact t.outside

theorem Quartet.fixedBreak (t : Quartet u v w z) :
    zL ℝ ∉ closure (products (fixed (fourSpace u v w z)) : Set Fourth) := by
  apply noProductLimit
  rw [productsEq (fixedAdd _)]
  exact t.outside

end
end KSGram
