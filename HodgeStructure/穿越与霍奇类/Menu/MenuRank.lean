import PoolGap
import Mathlib.LinearAlgebra.Matrix.Rank

open Matrix Module MeasureTheory Set Finset
namespace TestCost
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : Type*} [Fintype κ] {p : κ → ℚ} {z : κ → Eight → ℤ}

theorem min_size (h : coefs rootG p z) : 8 ≤ Fintype.card κ := by
  let B := Matrix.of fun i k => (z k i : ℚ)
  let C := Matrix.of fun k j => p k * (z k j : ℚ)
  let D : Matrix Eight Eight ℚ := rootU.map (Int.castRingHom ℚ)
  have hg : B * C = rootG.map (Int.castRingHom ℚ) := by
    ext i j
    rw [Matrix.mul_apply]
    change ∑ k, (z k i : ℚ) * (p k * (z k j : ℚ)) = (rootG i j : ℚ)
    rw [←h i j]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hi : B * (C * D) = 1 := by
    rw [← Matrix.mul_assoc,hg]
    unfold D
    rw [← Matrix.map_mul,unimodular]
    exact map_one (Int.castRingHom ℚ).mapMatrix
  have hp := (Matrix.rank_mul_le_left B (C * D)).trans B.rank_le_card_width
  rwa [hi,Matrix.rank_one,Fintype.card_fin] at hp

theorem exact_eight :
    (∀ (n : ℕ) (p : Fin n → ℚ) (z : Fin n → Eight → ℤ), coefs rootG p z → 8 ≤ n) ∧
    (∑ _ : Eight, (8:ℚ)⁻¹) = 1 ∧ (∀ i, rootZ.col i ≠ 0) ∧
      coefs rootG (fun _ : Eight => (8:ℚ)⁻¹) rootZ.col := by
  refine ⟨fun n _ _ h => ?_,?_,nonzero_col,table8⟩
  · simpa using min_size h
  norm_num [Eight]

end
end TestCost
