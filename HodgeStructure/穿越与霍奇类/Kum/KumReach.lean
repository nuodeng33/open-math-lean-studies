import KumRows
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp

namespace KumData
open Finset
noncomputable section

theorem viaSum {n : ℕ} (f : Fin n → ℤ) :
    ((List.finRange n).map f).sum = ∑ i, f i := by
  rw [← List.sum_toFinset f (List.nodup_finRange n),List.toFinset_finRange]

def actMat (A : Table) (v : J → ℝ) (i : J) : ℝ := ∑ j, (A i j : ℝ) * v j

theorem recover {A N : Table} {k : ℤ}
    (h : ∀ i j, compose N A i j = if i = j then k else 0)
    (v : J → ℝ) (i : J) : actMat N (actMat A v) i = k * v i := by
  have a : ∀ j, ∑ l, (N i l : ℝ) * A l j = if i = j then (k : ℝ) else 0 := by
    intro j
    have u := congrArg (Int.cast (R := ℝ)) (h i j)
    simpa only [compose, viaSum, Int.cast_sum, Int.cast_mul, Int.cast_ite,
      Int.cast_zero] using u
  simp only [actMat, mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul, a, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]

theorem injective {A N : Table} {k : ℤ} (hk : (k:ℝ) ≠ 0)
    (h : ∀ i j, compose N A i j = if i = j then k else 0) :
    Function.Injective (actMat A) := by
  intro v w e
  funext i
  apply mul_left_cancel₀ hk
  rw [← recover h v i, ← recover h w i, e]

theorem allColumns : Function.Injective (actMat col) :=
  injective (k := 48) (by norm_num) idC

theorem allRaw : Function.Injective (actMat fun i j =>
     col i j + 2 * eps i * mu10 j) := by
  have a : raw = fun i j => col i j + 2 * eps i * mu10 j := by
    funext i j
    exact translate i j
  rw [← a]
  exact injective (k := 13008) (by norm_num) idR

def read22 (z : Fin 5 → ℝ) (v : J → ℝ) := (z, actMat col v)
theorem twentyTwo (z w : Fin 5 → ℝ) (v u : J → ℝ)
    (h : read22 z v = read22 w u) : z = w ∧ v = u :=
  ⟨congrArg Prod.fst h, allColumns (congrArg Prod.snd h)⟩

theorem fourLeaf (a b c d e : ℝ)
    (h₁ : a ≤ c) (h₂ : b ≤ c) (h₃ : c ≤ d) (h₄ : c ≤ e)
    (hne : a ≠ c ∨ b ≠ c ∨ c ≠ d ∨ c ≠ e) :
    a+b-d-e < 0 := by
  rcases hne with h|h|h|h
  · linarith [lt_of_le_of_ne h₁ h]
  · linarith [lt_of_le_of_ne h₂ h]
  · linarith [lt_of_le_of_ne h₃ h]
  · linarith [lt_of_le_of_ne h₄ h]

end
end KumData
