module

public import PolygonXC.Basic

/-! Normalize the columns of a nonnegative factor so that the encoded vector
has the same total mass as the original slack. Unused columns are harmless. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC

open PolygonXC

theorem balance_coefficients {n r : ℕ} {J : Type} {M : Fin n → J → ℝ}
    (h : Width M r) :
    ∃ (U : Fin n → Fin r → ℝ) (c : J → Fin r → ℝ),
      (∀ i k, 0 ≤ U i k) ∧ (∀ j k, 0 ≤ c j k) ∧
      (∀ i j, M i j = ∑ k, U i k * c j k) ∧
      ∀ j, ∑ i, M i j = ∑ k, c j k := by
  obtain ⟨V, hv, hw⟩ := h
  choose b hb he using hw
  let a (k : Fin r) := ∑ i, V i k
  have ha (k) : 0 ≤ a k := Finset.sum_nonneg (fun i _ ↦ hv i k)
  refine ⟨fun i k ↦ V i k / a k, fun j k ↦ a k * b j k,
    fun i k ↦ div_nonneg (hv i k) (ha k), fun j k ↦ mul_nonneg (ha k) (hb j k), ?_, ?_⟩
  · intro i j
    rw [he]
    apply Finset.sum_congr rfl
    intro k _
    change V i k * b j k = V i k / a k * (a k * b j k)
    rcases (hv i k).eq_or_lt with h₀ | hgt
    · simp only [← h₀, zero_div, zero_mul]
    · have hpos : 0 < a k := hgt.trans_le
        (Finset.single_le_sum (fun l _ ↦ hv l k) (Finset.mem_univ i))
      rw [← mul_assoc, div_mul_cancel₀ _ hpos.ne']
  · intro j
    simp only [he, a, Finset.sum_mul]
    rw [Finset.sum_comm]

end FixedXC
