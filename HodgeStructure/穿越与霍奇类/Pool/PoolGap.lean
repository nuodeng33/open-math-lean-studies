import PoolColumns

open Matrix Module MeasureTheory Set Finset
namespace TestCost
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open TiltChoice

def measured8 (x : Eight → ℝ) (i : Eight) := castVec (rootG.col i) ⬝ᵥ x

theorem upper_pair (x : Eight → ℝ) :
    (measured8 x 0)^2 + (measured8 x 1)^2 ≤ 2 * cost (toR rootG) x := by
  let a := -(measured8 x 0) / 2
  let b := -(measured8 x 1) / 2
  have hh : castVec (rootG.col 1) ⬝ᵥ axis8 0 = 0 := by
    rw [axis8,dotProduct_single,mul_one]
    have e : rootG 0 1 = 0 := by decide +kernel
    simp [castVec,e]
  have ht := positive8 (x + a • axis8 0 + b • axis8 1)
  rw [one_step8,one_step8,dotProduct_add,dotProduct_smul,hh,smul_zero,add_zero] at ht
  unfold a b measured8 at *
  nlinarith

omit [DecidableEq ι] in
theorem single_price (A : Matrix ι Eight ℝ) :
    ∃ z : Eight → ℤ, z ≠ 0 ∧ (A *ᵥ castVec z) ⬝ᵥ (A *ᵥ castVec z) ≤
       (A * toR rootG * Aᵀ).trace := by
  have hp : (toR rootG).PosSemidef := by
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_,fun x => ?_⟩
    · rw [Matrix.IsHermitian,conjTranspose_eq_transpose_of_trivial]
      exact g_symmetric
    · rw [star_trivial]
      exact positive8 _
  have hn : rootG ≠ 0 := by
    intro he
    have h := unimodular
    rw [he,zero_mul] at h
    exact zero_ne_one h
  obtain ⟨z,hz,_,hl⟩ := witness A hp hn
  exact ⟨z,hz,hl⟩

theorem sharp_ratio (r : ℝ) :
    (∃ z : Eight → ℤ, z ≠ 0 ∧
      ∀ x, (castVec z ⬝ᵥ x)^2 ≤ r * cost (toR rootG) x) ↔ 2 ≤ r := by
  constructor
  · rintro ⟨z,hn,h⟩
    obtain ⟨x,hx,he⟩ := obstruction hn
    exact le_of_mul_le_mul_right (he.trans (h x)) hx
  · intro h
    refine ⟨rootG.col 0,?_,fun x => ?_⟩
    · intro hz
      exact (by decide +kernel : rootG 0 0 ≠ 0) (congrFun hz 0)
    change (measured8 x 0)^2 ≤ _
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans
      ((upper_pair x).trans (mul_le_mul_of_nonneg_right h (positive8 x)))

theorem joint_gap :
    (¬ ∃ z : Eight → ℤ, z ≠ 0 ∧ ∀ x, (castVec z ⬝ᵥ x)^2 ≤ cost (toR rootG) x) ∧
    (∃ u v : Eight → ℤ, u ≠ 0 ∧ v ≠ 0 ∧
      ∀ x, ((castVec u ⬝ᵥ x)^2 + (castVec v ⬝ᵥ x)^2) / 2 ≤ cost (toR rootG) x) ∧
    (∀ i, rootZ.col i ≠ 0) ∧
    (∀ x, cost (toR rootG) x = (8:ℝ)⁻¹ * ∑ i, (castVec (rootZ.col i) ⬝ᵥ x)^2) := by
  refine ⟨?_,?_, nonzero_col,certificate8⟩
  · simpa using (mt (sharp_ratio 1).mp (by norm_num : ¬ (2:ℝ) ≤ 1))
  refine ⟨rootG.col 0,rootG.col 1,?_,?_,fun x => ?_⟩
  · exact fun h => (by decide +kernel : rootG 0 0 ≠ 0) (congrFun h 0)
  · exact fun h => (by decide +kernel : rootG 1 1 ≠ 0) (congrFun h 1)
  change ((measured8 x 0)^2 + (measured8 x 1)^2)/2 ≤ _
  linarith [upper_pair x]

end
end TestCost
