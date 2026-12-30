import KSFinalHdRemainder

namespace KSFinal
namespace OneDet

variable {R : Type*} [CommRing R]
variable {d : ℕ}

theorem exchange (h : ℕ → R) (u v : Fin (d+1) → R) (i : ℕ) :
    ∑ j, u j * read h v (i+j.val) = ∑ j, v j * read h u (i+j.val) := by
  simp only [read, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro j _
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [show i + k.val + j.val = i + j.val + k.val by omega]
  ring

theorem lower_from_previous (h : ℕ → R) (q u : Fin (d+1) → R)
    (hq : q (Fin.last d) = 1) (hu : u (Fin.last d) = 0)
    (i : ℕ) (hi : d ≤ i) (c : R)
    (hl : ∀ l, l < i → c ∣ read h q l ∧ c ∣ read h u l) :
    c ∣ read h u i := by
  have he := exchange h q u (i-d)
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (f := fun j => u j * read h q (i-d+j.val)),
    hq, hu, zero_mul, one_mul, add_zero, Fin.val_last, Nat.sub_add_cancel hi] at he
  have hh := eq_sub_of_add_eq' he
  rw [hh]
  apply dvd_sub
  · apply Finset.dvd_sum
    intro j _
    exact dvd_mul_of_dvd_right (hl _ (by simp only [Fin.val_castSucc]; omega)).1 _
  · apply Finset.dvd_sum
    intro j _
    exact dvd_mul_of_dvd_right (hl _ (by simp only [Fin.val_castSucc]; omega)).2 _

end OneDet
end KSFinal
