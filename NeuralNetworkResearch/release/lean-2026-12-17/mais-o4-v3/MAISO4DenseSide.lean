import MAISO4Central
import MAISO4Compact
/-! # §3. The dense comparison in every stated width -/
open scoped BigOperators Classical
namespace MAIS.O4.Dense
noncomputable section
variable {a b c t x y r p w z D : ℝ}

open MeasureTheory SparseUniform O4FirstCap Rank

theorem every_three {S : ℝ} (hS : 0 ≤ S) (hu : S < 1) :
    (1-S)^3 * B₄ ≤ frontier 3 2 S 1 := by
  obtain ⟨U,a,h⟩ := attainment 2 3 hS hu zero_le_one le_rfl
  obtain ⟨z,hz,_⟩ := unique_block (by decide) hS hu h
  have hd := Pack.dense_bound 2 U a z hz.1 hz.2.1
  exact (mul_le_mul_of_nonneg_left hd (pow_nonneg (sub_nonneg.mpr hu.le) 3)).trans
    ((dense_lower U a hS hu.le).trans_eq h.2)

theorem dense_side {n m : ℕ} {S : ℝ} (hn : 3 ≤ n) (hm : m = n+1)
    (hS : 0 ≤ S) (hu : S ≤ 1/16000) :
    (frontier m n S 1 + 103253/40500000000 ≤ frontier 3 2 S 1) ∧
    (∀ (W : Net n m) (b : X m), optimum S 1 W b →
      ∀ z : X m, nullLine W z → 4 ≤ supportSize z) := by
  have hlt : S < 1 := by linarith
  refine ⟨?_,fun _ _ h z hz => circuit_ge_four_of_dense Pack.dense_bound hn hm hS hu h z hz⟩
  exact (add_le_add_right (trial_bound_all hn hm hS hlt) _).trans
    ((certified_margin hS hu).trans (every_three hS hlt))

#print axioms every_three
#print axioms dense_side

end
end MAIS.O4.Dense
