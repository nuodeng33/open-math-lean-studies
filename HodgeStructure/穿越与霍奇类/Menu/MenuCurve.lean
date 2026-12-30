import MenuBounds

open Matrix Module MeasureTheory Set Finset
namespace TestCost
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open TiltChoice

def available (n : ℕ) (r : ℝ) :=
  ∃ m : ℕ, m ≤ n ∧ ∃ (p : Fin m → ℝ) (z : Fin m → Eight → ℤ), meets p z r

theorem tradeoff {n : ℕ} {r : ℝ} (hn : 0 < n) :
    available n r ↔ 2 / (min n 8 : ℕ) ≤ r := by
  have hm : 0 < min n 8 := lt_min hn (by decide)
  have hpos : (0:ℝ) < (min n 8 : ℕ) := by exact_mod_cast hm
  rw [div_le_iff₀ hpos,mul_comm r]
  constructor
  · rintro ⟨m,hk,p,z,h⟩
    have hc := ceiling h
    have hr : 0 ≤ r := by linarith
    by_cases hi : n ≤ 8
    · rw [min_eq_left hi]
      have h' := face_bound h
      rw [Fintype.card_fin] at h'
      exact h'.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hr)
    · simpa [min_eq_right (le_of_not_ge hi)] using hc
  · intro hr
    exact ⟨_,min_le_left _ _, edge hm (min_le_right _ _) hr⟩

theorem all_budgets :
    (∀ n : ℕ, 0 < n → ∀ r, available n r ↔ 2 / (min n 8 : ℕ) ≤ r) ∧
    (∀ n : ℕ, 0 < n → (available n 1 ↔ 2 ≤ n)) ∧
    (∀ n : ℕ, (∃ (p : Fin n → ℚ) (z : Fin n → Eight → ℤ), coefs rootG p z) → 8 ≤ n) ∧
    (∑ _ : Eight, (8:ℚ)⁻¹) = 1 ∧ (∀ i, rootZ.col i ≠ 0) ∧
        coefs rootG (fun _ : Eight => (8:ℚ)⁻¹) rootZ.col := by
  refine ⟨fun _ h _ => tradeoff h,fun n hn => ?_,?_,exact_eight.2⟩
  · have hp : (0:ℝ) < (min n 8 : ℕ) := by exact_mod_cast lt_min hn (by decide : 0 < 8)
    rw [tradeoff hn,div_le_iff₀ hp,one_mul]
    exact_mod_cast (show 2 ≤ min n 8 ↔ 2 ≤ n by omega)
  · rintro n ⟨p,z,h⟩
    exact exact_eight.1 n p z h

end
end TestCost
