import PCIncidence
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.NormNum

namespace ParityCup

variable {n r : ℕ} {M : Type*} [AddCommGroup M]
variable {J : Type*} [Fintype J]
variable {H : Type*} [AddCommGroup H] [Module ℚ H]
variable {φ : Cell n r → Cell n r → J → M →+ ℤ} {h u : M}

theorem rat_unit (lo : LowerOdd φ h u) (hi : DistinctTest φ h) :
    IsUnit ((Int.castRingHom ℚ).mapMatrix (Matrix.of (read φ h))) := by
  have hn : (Matrix.of (read φ h)).det ≠ 0 := by
    intro he
    have hd := determinant lo hi
    rw [he,Int.cast_zero] at hd
    exact zero_ne_one hd
  rw [Matrix.isUnit_iff_isUnit_det,← RingHom.map_det,Int.coe_castRingHom,
    isUnit_iff_ne_zero,Int.cast_ne_zero]
  exact hn

theorem independent (lo : LowerOdd φ h u) (hi : DistinctTest φ h)
    {v : Cell n r → H} {l : Cell n r → H →ₗ[ℚ] ℚ}
    (hc : ∀ x y, l y (v x) = (read φ h x y : ℚ)) :
    LinearIndependent ℚ v := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg x
  have eq : g = 0 := by
    apply Matrix.vecMul_injective_of_isUnit (rat_unit lo hi)
    dsimp only
    rw [Matrix.zero_vecMul]
    funext y
    have h0 := congrArg (l y) hg
    simp only [map_sum,map_smul,smul_eq_mul,hc,map_zero] at h0
    exact h0
  exact congrFun eq x

theorem card_cell (n r : ℕ) : Fintype.card (Cell n r) = n.choose r ^ 2 := by
  simp only [Cell,Pick,Fintype.card_prod,Fintype.card_coe,Finset.card_powersetCard,
    Finset.card_univ,Fintype.card_fin,sq]

theorem rank_lower [Module.Finite ℚ H]
    (lo : LowerOdd φ h u) (hi : DistinctTest φ h)
    {v : Cell n r → H} {l : Cell n r → H →ₗ[ℚ] ℚ}
    (hc : ∀ x y, l y (v x) = (read φ h x y : ℚ)) :
    n.choose r ^ 2 ≤ Module.finrank ℚ H := by
  rw [← card_cell]
  exact (independent lo hi hc).fintype_card_le_finrank

theorem all_degrees {b : ℕ → ℕ} (h : ∀ i ≤ n, n.choose i ^ 2 ≤ b i) :
    (2*n).choose n ≤ ∑ i ∈ Finset.range (n+1), b i := by
  rw [← Nat.sum_range_choose_sq]
  exact Finset.sum_le_sum fun i hi ↦ h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))

theorem actual_numbers (b : ℕ → ℕ) (h : ∀ i ≤ 20, (20:ℕ).choose i ^ 2 ≤ b i) :
    34134779536 ≤ b 10 ∧ 137846528820 ≤ ∑ i ∈ Finset.range 21, b i := by
  have a := h 10 (by decide)
  have k := all_degrees h
  have p := Nat.choose_mul_factorial_mul_factorial (show 10 ≤ 20 by decide)
  have q := Nat.choose_mul_factorial_mul_factorial (show 20 ≤ 40 by decide)
  have h10 : Nat.factorial 10 = 3628800 := by rfl
  have h20 : Nat.factorial 20 = 2432902008176640000 := by rfl
  have h40 : Nat.factorial 40 = 815915283247897734345611269596115894272000000000 := by rfl
  rw [show 20-10=10 by decide,h10,h20] at p
  rw [show 40-20=20 by decide,h20,h40] at q
  have e : (20:ℕ).choose 10 = 184756 := by
    rw [mul_assoc] at p
    exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 3628800 * 3628800) p
  have d : (2*20:ℕ).choose 20 = 137846528820 := by
    rw [mul_assoc] at q
    exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2432902008176640000 * 2432902008176640000) q
  rw [e] at a
  rw [d] at k
  exact ⟨a,k⟩

end ParityCup