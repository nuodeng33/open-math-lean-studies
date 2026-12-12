import Mathlib.Tactic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Real.Sqrt

namespace MF25.BSimpleFold

theorem odd_sum {ι : Type*} [Fintype ι] (e f : ι → ℕ) (i0 : ι)
    (he : e i0 = 2) (hf : f i0 = 1) (h : ∀ i, i ≠ i0 → Even (f i) ∨ e i = 1) :
    Odd (∑ i, (f i : ℤ) * ((e i : ℤ) - 1)) := by
  classical
  let w := fun i : ι => (f i : ℤ) * ((e i : ℤ) - 1)
  have hw : w i0 = 1 := by simp [w, he, hf]
  have hsum : (2 : ℤ) ∣ ∑ i ∈ Finset.univ.erase i0, w i := by
    apply Finset.dvd_sum
    intro i hi
    rcases h i (Finset.mem_erase.mp hi).1 with hi' | hi'
    · have hd : (2 : ℕ) ∣ f i := even_iff_two_dvd.mp hi'
      exact dvd_mul_of_dvd_left (by exact_mod_cast hd : (2 : ℤ) ∣ (f i : ℤ)) _
    · simp [w, hi']
  obtain ⟨m, hm⟩ := hsum
  change Odd (∑ i, w i)
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i0), hw, hm]
  exact ⟨m, rfl⟩

theorem simple_root (a b c : ℝ) (ha : a ≠ 0) (hd : 0 < b^2 - 4*a*c) :
    ∃ x : ℝ, a*x^2 + b*x + c = 0 ∧ 2*a*x + b ≠ 0 := by
  let x := (Real.sqrt (b^2 - 4*a*c) - b) / (2*a)
  have hx : 2*a*x + b = Real.sqrt (b^2 - 4*a*c) := by
    unfold x
    rw [mul_div_cancel₀ _ (mul_ne_zero two_ne_zero ha), sub_add_cancel]
  refine ⟨x, ?_, hx.trans_ne (Real.sqrt_pos.mpr hd).ne'⟩
  have hs : (2*a*x + b)^2 = b^2 - 4*a*c := by rw [hx, Real.sq_sqrt hd.le]
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) ha)
  linear_combination hs

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

theorem g_value (g : ZMod 101) (h : 55*g + 88 = 0) : g = 59 := by
  have he : ∀ z : ZMod 101, 55*z + 88 = 0 → z = 59 := by decide
  exact he g h

theorem c_value (c : ZMod 101) (h : 45*c = 84) : c = 49 := by
  have he : ∀ z : ZMod 101, 45*z = 84 → z = 49 := by decide
  exact he c h

theorem beta_value (β : ZMod 101) (h : 9*β = -3) : β = -1/3 := by
  rw [eq_div_iff (by decide : (3 : ZMod 101) ≠ 0)]
  have he : ∀ z : ZMod 101, 9*z = -3 → z*3 = -1 := by decide
  exact he β h

theorem no_root : ∀ a : ZMod 101, a^2 + 38*a + 70 ≠ 0 := by decide

#print axioms odd_sum
#print axioms simple_root
#print axioms g_value
#print axioms c_value
#print axioms beta_value
#print axioms no_root

end MF25.BSimpleFold
