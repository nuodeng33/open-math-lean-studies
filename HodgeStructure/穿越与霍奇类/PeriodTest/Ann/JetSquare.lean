import JetDegree
import Mathlib.RingTheory.Ideal.Operations

/-! Elimination in the Artinian quotient followed by actual square-ideal membership. -/
namespace SecondJet
open Matrix

variable {ι R S : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing S]

theorem columnKill (d : ℕ) (e : ι → ℕ) (pos : ∀ i, 0 < e i) (bd : ∀ i, e i < d)
    (sum : (∑ _ : ι, d) = (∑ i, e i) + ∑ i, e i)
    (ε : R →+* R) (unit : ∀ r, ε r = r → r ≠ 0 → IsUnit r)
    (D B W : Matrix ι ι R) (hD : D.det ≠ 0)
    (neg : ∀ i j, e i + e j < d → B i j = 0)
    (fix : ∀ i j, e i + e j = d → ε (B i j) = B i j)
    (row : ∀ i, e i + 1 < d → ∀ j, D i j = (B * W) i j)
    (x : ι → R) (euler : D *ᵥ x = 0) :
    ∀ j, e j ≠ 1 → (W *ᵥ x) j = 0 := by
  obtain ⟨σ, hm⟩ := matched d e pos sum D B W hD neg row
  let U := fillRows d e σ B
  let V := fillCols e σ W D
  have hU : IsUnit U.det := restoredUnit d e bd sum ε unit D B W hD neg fix row σ hm
  have hUV : U * V = D := restored d e bd D B W neg row σ hm
  have hx : V *ᵥ x = 0 := by
    calc
      V *ᵥ x = (U⁻¹ * U) *ᵥ (V *ᵥ x) := by rw [U.nonsing_inv_mul hU, one_mulVec]
      _ = U⁻¹ *ᵥ (D *ᵥ x) := by rw [← mulVec_mulVec, mulVec_mulVec x, hUV]
      _ = 0 := by rw [euler, mulVec_zero]
  intro j hj
  have hj' := congrFun hx j
  simpa only [V, fillCols, Matrix.mulVec, Matrix.of_apply, ite_eq_right hj, Pi.zero_apply] using hj'

theorem linearKill (e : ι → ℕ) (D : Matrix ι ι R)
    (dual : ∀ i, e i = 1 → ∃ t : ι → R,
      ∀ j, e j = 1 → (D *ᵥ t) j = if j = i then 1 else 0)
    (p : ι → R) (diff : Dᵀ *ᵥ p = 0)
    (other : ∀ j, e j ≠ 1 → p j = 0) : ∀ i, p i = 0 := by
  intro i
  by_cases hi : e i = 1
  · obtain ⟨t, ht⟩ := dual i hi
    have hzero : ∑ j, (D *ᵥ t) j * p j = 0 := by
      calc
        ∑ j, (D *ᵥ t) j * p j = ∑ j, ∑ k, t k * (D j k * p j) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
          exact Finset.sum_congr rfl (fun k _ ↦ by ac_rfl)
        _ = ∑ k, t k * (Dᵀ *ᵥ p) k := by
          rw [Finset.sum_comm]
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
        _ = 0 := by simp [diff]
    rw [Finset.sum_eq_single i] at hzero
    · simpa [ht i hi] using hzero
    · intro j _ hji
      by_cases hj : e j = 1
      · simp [ht j hj, hji]
      · simp [other j hj]
    · simp
  · exact other i hi

theorem inSquare (d : ℕ) (e : ι → ℕ) (pos : ∀ i, 0 < e i) (bd : ∀ i, e i < d)
    (sum : (∑ _ : ι, d) = (∑ i, e i) + ∑ i, e i)
    (ε : R →+* R) (unit : ∀ r, ε r = r → r ≠ 0 → IsUnit r)
    (D B W : Matrix ι ι R) (hD : D.det ≠ 0)
    (neg : ∀ i j, e i + e j < d → B i j = 0)
    (fix : ∀ i j, e i + e j = d → ε (B i j) = B i j)
    (row : ∀ i, e i + 1 < d → ∀ j, D i j = (B * W) i j)
    (dual : ∀ i, e i = 1 → ∃ t : ι → R,
      ∀ j, e j = 1 → (D *ᵥ t) j = if j = i then 1 else 0)
    (x : ι → R) (euler : D *ᵥ x = 0)
    (diff : Dᵀ *ᵥ (W *ᵥ x) = 0)
    (I : Ideal S) (π : S →+* R) (ker : ∀ p, π p = 0 → p ∈ I)
    (F : S) (h r : ι → S) (hu : ∀ i, h i ∈ I)
    (expansion : F = ∑ i, h i * r i) (hr : ∀ i, π (r i) = (W *ᵥ x) i) :
    F ∈ I ^ 2 := by
  have kill := columnKill d e pos bd sum ε unit D B W hD neg fix row x euler
  have z := linearKill e D dual (W *ᵥ x) diff kill
  rw [expansion, pow_two]
  exact Submodule.sum_mem _ fun i _ ↦ Ideal.mul_mem_mul (hu i) (ker _ ((hr i).trans (z i)))

end SecondJet
