import SpokeGrid

namespace LocalArity
open Finset
noncomputable section
variable {R : Type*} [CommRing R] {x y : R} {i j : ℕ}

theorem corner [IsDomain R] [DecompositionMonoid R] (hx : x ≠ 0) (hy : y ≠ 0)
    (hr : IsRelPrime x y) {c : R} :
    x^i*y^j*c ∈ pair (x^(i+1)) (y^(j+1)) ↔ c ∈ pair x y := by
  constructor
  · intro ha
    obtain ⟨a,h1,b,h2,e⟩ := Submodule.mem_sup.mp ha
    obtain ⟨r,rfl⟩ := Ideal.mem_span_singleton.mp h1
    obtain ⟨s,rfl⟩ := Ideal.mem_span_singleton.mp h2
    have hs : x^i ∣ s := by
      apply hr.pow.dvd_of_dvd_mul_left (y := y^(j+1))
      rw [eq_sub_of_add_eq' e]
      exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
        (dvd_mul_of_dvd_left (pow_dvd_pow _ (Nat.le_succ i)) _)
    have ht : y^j ∣ r := by
      apply hr.symm.pow.dvd_of_dvd_mul_left (y := x^(i+1))
      rw [eq_sub_of_add_eq e]
      exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
        (dvd_mul_of_dvd_left (pow_dvd_pow _ (Nat.le_succ j)) _)
    obtain ⟨t,rfl⟩ := ht
    obtain ⟨u,rfl⟩ := hs
    have hc : c = x*t+y*u := by
      apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero i hx) (pow_ne_zero j hy))
      linear_combination -e
    rw [hc]
    exact (pair x y).add_mem (Ideal.mul_mem_right _ _ (first x y))
      (Ideal.mul_mem_right _ _ (second x y))
  · intro hc
    obtain ⟨a,h1,b,h2,e⟩ := Submodule.mem_sup.mp hc
    obtain ⟨r,rfl⟩ := Ideal.mem_span_singleton.mp h1
    obtain ⟨s,rfl⟩ := Ideal.mem_span_singleton.mp h2
    rw [←e]
    exact Submodule.mem_sup.mpr ⟨_,Ideal.mem_span_singleton.mpr ⟨y^j*r,rfl⟩,
      _,Ideal.mem_span_singleton.mpr ⟨x^i*s,rfl⟩,by ring⟩

theorem border (x y : R) (i j : ℕ) :
    (x+y)^(i+j) - x^i*y^j*((i+j).choose i : R) ∈ pair (x^(i+1)) (y^(j+1)) := by
  rw [add_pow,← add_sum_erase _ _ (show i ∈ range (i+j+1) by simp),Nat.add_sub_cancel_left,
    add_sub_cancel_left]
  apply Ideal.sum_mem
  intro k hk
  apply Ideal.mul_mem_right
  rcases lt_or_gt_of_ne (mem_erase.mp hk).1 with h|h
  · exact Ideal.mul_mem_left _ _ (Ideal.mem_of_dvd _ (pow_dvd_pow y (by omega)) (second _ _))
  · exact Ideal.mul_mem_right _ _ (Ideal.mem_of_dvd _ (pow_dvd_pow x h) (first _ _))

end
end LocalArity
