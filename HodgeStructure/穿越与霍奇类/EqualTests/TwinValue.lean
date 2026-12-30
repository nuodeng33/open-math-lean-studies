import SpokeShear

namespace LocalArity
open Finset Polynomial
noncomputable section
variable {R : Type*} [CommRing R] {x y : R}

def evenBox (x y : R) (k : ℕ) := pair (x^(k+1)) (y^(k+1))
def bentBox (x y : R) (k : ℕ) := pair (x^(k+1)) (y^k * (y-x))

theorem part (x y : R) (k : ℕ) : y^k*(y-x) ∈ pair x y ^ (k+1) := by
  rw [pow_succ]
  exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (second _ _) _)
    ((pair x y).sub_mem (second x y) (first x y))

theorem comparable (h : x ∣ y ∨ y ∣ x) (k : ℕ) :
    evenBox x y k = bentBox x y k := by
  have hx := first (x^(k+1)) (y^k * (y-x))
  have hy : y^(k+1) ∈ bentBox x y k := by
    rcases h with h|h
    · exact (bentBox x y k).mem_of_dvd (pow_dvd_pow_of_dvd h _) hx
    obtain ⟨c,rfl⟩ := h
    let Q := Ideal.Quotient.mk (bentBox (y*c) y k)
    have h0 : Q (y^k * (y - y*c)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (second _ _)
    have h1 : Q ((y*c)^(k+1)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
    rw [mul_sub,← mul_assoc,← pow_succ,map_sub,map_mul,sub_eq_zero] at h0
    rw [mul_pow,map_mul] at h1
    have hr : ∀ n : ℕ, Q (y^(k+1)) * (Q c)^n = Q (y^(k+1)) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ (Q c) n,← mul_assoc,ih,h0.symm]
    rw [map_pow Q c,hr] at h1
    exact Ideal.Quotient.eq_zero_iff_mem.mp h1
  apply le_antisymm (sup_le le_sup_left ((Ideal.span_singleton_le_iff_mem _).mpr hy))
  apply sup_le le_sup_left
  apply (Ideal.span_singleton_le_iff_mem _).mpr
  rw [mul_sub,← pow_succ]
  apply (evenBox x y k).sub_mem (second _ _)
  rcases h with h|h
  · have hd : x^(k+1) ∣ y^k * x := by rw [pow_succ]; exact mul_dvd_mul (pow_dvd_pow_of_dvd h _) (dvd_refl _)
    exact (evenBox x y k).mem_of_dvd hd (first _ _)
  · have hd : y^(k+1) ∣ y^k * x := by rw [pow_succ]; exact mul_dvd_mul (dvd_refl _) h
    exact (evenBox x y k).mem_of_dvd hd (second _ _)

end
end LocalArity
