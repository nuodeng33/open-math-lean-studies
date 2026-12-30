import RidgeLocal
import Mathlib.Tactic.Choose

namespace Ridge
open Finset Polynomial
noncomputable section

def scaled (p : ℤ) (g : ℕ → ℚ) (n : ℕ) :=
  ∀ i ∈ range (n+1), ∀ j ∈ range (n+1), i ≠ j →
    ∃ d : ℤ, ¬ p ∣ d ∧ g i - g j = (ticks i - ticks j)*d

variable {p : ℤ} {g : ℕ → ℚ} {n : ℕ}

theorem distinct (hs : scaled p g n) : Set.InjOn g (range (n+1)) := by
  intro i hi j hj he
  by_contra h
  obtain ⟨d,hd,hg⟩ := hs i hi j hj h
  have hd' : d ≠ 0 := fun e => hd (by rw [e];exact dvd_zero _)
  have hv : ticks i - ticks j ≠ 0 :=
    sub_ne_zero.mpr (fun e => h (Nat.cast_injective e))
  exact mul_ne_zero hv (Int.cast_ne_zero.mpr hd') (hg.symm.trans (sub_eq_zero.mpr he))

theorem denominator_factor (hp : Prime p) (hs : scaled p g n)
    (i : ℕ) (hi : i ∈ range (n+1)) :
    ∃ d : ℤ, ¬ p ∣ d ∧
    ∏ j ∈ (range (n+1)).erase i, (g i - g j) =
      (∏ j ∈ (range (n+1)).erase i, (ticks i-ticks j)) * (d:ℚ) := by
  let s := (range (n+1)).erase i
  have h : ∀ j ∈ s, ∃ d : ℤ, ¬ p ∣ d ∧ g i - g j = (ticks i - ticks j)*d := by
    intro j hj
    obtain ⟨he,hj⟩ := mem_erase.mp hj
    exact hs i hi j hj he.symm
  choose! f hd he using h
  refine ⟨∏ j ∈ s, f j, avoid_prod hp _ _ hd,?_⟩
  rw [Int.cast_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl he

theorem contribution (hp : Prime p) (hs : scaled p g n)
    (i : ℕ) (hi : i ∈ range (n+1)) (y : ℤ) :
    valid p (n.factorial * ((y:ℚ) / ∏ j ∈ (range (n+1)).erase i, (g i - g j))) := by
  obtain ⟨d,hd,hg⟩ := denominator_factor hp hs i hi
  obtain ⟨k,hk⟩ := basis_pay hi
  refine ⟨d,k*y,hd,?_⟩
  have h0 : d ≠ 0 := fun e => hd (by rw [e];exact dvd_zero _)
  have he : (d:ℚ) ≠ 0 := Int.cast_ne_zero.mpr h0
  rw [hg,Int.cast_mul,←hk,div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev]
  calc
    _ = ((d:ℚ) * (d:ℚ)⁻¹) * ((n.factorial:ℚ) *
        (∏ j ∈ (range (n+1)).erase i, (ticks i - ticks j))⁻¹ * y) := by ring
    _ = _ := by rw [mul_inv_cancel₀ he,one_mul]

end
end Ridge
