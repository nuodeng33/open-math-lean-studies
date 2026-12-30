import KSFinalHdShift

namespace KSFinal
namespace OneDet

variable {R : Type*} [CommRing R]
variable {d : ℕ}

variable [Algebra ℚ R]

/-- Division without using the fraction field. -/
def residual (D : Derivation ℚ R R) (q : Fin (d+1) → R) (j : Fin (d+1)) :=
  q (Fin.last d) * linearShift D q j - linearShift D q (Fin.last d) * q j

theorem residual_last (D : Derivation ℚ R R) (q : Fin (d+1) → R) :
    residual D q (Fin.last d) = 0 := by
  simp [residual, mul_comm]

theorem residual_pair (D : Derivation ℚ R R) (q : Fin (d+1) → R)
    (h : ℕ → R) (i : ℕ) :
    read h (residual D q) i = q (Fin.last d) * read h (linearShift D q) i -
      linearShift D q (Fin.last d) * read h q i := by
  simp [read, residual, sub_mul, Finset.sum_sub_distrib, mul_assoc, Finset.mul_sum]

theorem equation (D : Derivation ℚ R R) (h : ℕ → R) (hd : TaylorRule D h)
    (q : Fin (d+1) → R) (hq : q (Fin.last d) = 1) (i : ℕ) :
    ((i+d+1 : ℕ) : R) * read h q (i+1) =
    D (read h q i) - linearShift D q (Fin.last d) * read h q i -
    read h (residual D q) i := by
  rw [differentiated D h hd, residual_pair, hq]
  ring

theorem residual_initial (D : Derivation ℚ R R) (h : ℕ → R) (hd : TaylorRule D h)
    (q : Fin (d+1) → R) (hq : q (Fin.last d) = 1)
    (hh : ∀ i, i < d → read h q i = 0) (i : ℕ) (hi : i < d) :
    read h q d ∣ read h (residual D q) i := by
  have he := equation D h hd q hq i
  rw [hh i hi, map_zero, mul_zero, sub_zero, zero_sub] at he
  have hf := neg_eq_iff_eq_neg.mp he.symm
  rw [hf]
  by_cases hu : i + 1 = d
  · rw [hu]
    exact ⟨-((i+d+1 : ℕ) : R), by ring⟩
  · rw [hh (i+1) (by omega)]
    simp

end OneDet
end KSFinal
