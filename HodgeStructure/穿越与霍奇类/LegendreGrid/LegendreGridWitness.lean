import LegendreGridPrice

namespace LegendreGrid

open Matrix

variable {p : ℕ} [Fact p.Prime]

theorem some_cost (hp : 18 < p) :
    ∃ q : ℕ, 0 < q ∧ paid (ZMod p) q := by
  let A := first (ZMod p)
  let b := (second (ZMod p)).col 0
  have ha : A.det ≠ 0 := determinant_test hp
  refine ⟨A.det.natAbs, Int.natAbs_pos.mpr ha, ?_⟩
  rcases lt_or_gt_of_ne ha with hn | hp'
  · refine ⟨-cramer A b, ?_⟩
    change A *ᵥ (-cramer A b) = (A.det.natAbs : ℤ) • b
    rw [mulVec_neg, mulVec_cramer, Int.natCast_natAbs, abs_of_neg hn, neg_smul]
  · refine ⟨cramer A b, ?_⟩
    change A *ᵥ (cramer A b) = (A.det.natAbs : ℤ) • b
    rw [mulVec_cramer, Int.natCast_natAbs, abs_of_pos hp']

theorem unique_vector (hp : 18 < p) :
    Function.Injective (first (ZMod p)).mulVec := by
  intro x y h
  have he := congrArg ((first (ZMod p)).adjugate).mulVec h
  simp only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec] at he
  ext i
  exact mul_left_cancel₀ (determinant_test hp) (congrFun he i)

theorem shortest (hp : 18 < p) :
    ∃ q : ℕ, 0 < q ∧ paid (ZMod p) q ∧
      ∀ r : ℕ, 0 < r → paid (ZMod p) r → q ≤ r := by
  classical
  have he := some_cost hp
  exact ⟨Nat.find he, (Nat.find_spec he).1, (Nat.find_spec he).2,
    fun r hr h => Nat.find_min' he ⟨hr, h⟩⟩

end LegendreGrid
