import KSFinalHdTable

namespace KSFinal
namespace OneDet

variable {R : Type*} [CommRing R]
variable {d : ℕ}

/-- Push coefficients up by one. The multiplier at the discarded term is zero. -/
def raise (q : Fin (d+1) → R) (l : Fin (d+1)) :=
  ∑ j : Fin (d+1), if j.val + 1 = l.val then ((j.val : R) - d) * q j else 0

theorem raise_pair (q : Fin (d+1) → R) (h : ℕ → R) (i : ℕ) :
    read h (raise q) i =
      ∑ j : Fin (d+1), ((j.val : R) - d) * q j * h (i + j.val + 1) := by
  unfold read raise
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro j _
  by_cases hj : j.val = d
  · simp [hj]
  · let a : Fin (d+1) := ⟨j.val+1, by omega⟩
    rw [Finset.sum_eq_single a]
    · simp [a, Nat.add_assoc]
    · intro l _ hl
      have he : j.val + 1 ≠ l.val := fun hh => hl (Fin.ext hh.symm)
      simp [he]
    · simp

variable [Algebra ℚ R]

def linearShift (D : Derivation ℚ R R) (q : Fin (d+1) → R) (l : Fin (d+1)) :=
  D (q l) + raise q l

def TaylorRule (D : Derivation ℚ R R) (h : ℕ → R) :=
  ∀ i : ℕ, D (h i) = ((i+1 : ℕ) : R) * h (i+1)

theorem differentiated (D : Derivation ℚ R R) (h : ℕ → R) (hd : TaylorRule D h)
    (q : Fin (d+1) → R) (i : ℕ) :
    D (read h q i) = ((i+d+1 : ℕ) : R) * read h q (i+1) +
        read h (linearShift D q) i := by
  have hv : read h (linearShift D q) i =
      (∑ j : Fin (d+1), D (q j) * h (i + j.val)) + read h (raise q) i := by
    simp [read, linearShift, add_mul, Finset.sum_add_distrib]
  rw [hv, raise_pair]
  unfold read
  rw [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [D.leibniz, hd, smul_eq_mul, smul_eq_mul,
    show i+1+j.val = i+j.val+1 by omega]
  push_cast
  ring

end OneDet
end KSFinal
