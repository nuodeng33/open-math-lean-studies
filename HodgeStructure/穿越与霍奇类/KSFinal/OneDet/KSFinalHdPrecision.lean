import KSFinalHdCompression

namespace KSFinal
namespace OneDet

variable {R : Type*} [CommRing R]
variable {d : ℕ}

variable [Algebra ℚ R]

/-- The derivative never lowers the precision of any principal ideal. -/
def Preserves (D : Derivation ℚ R R) := ∀ a : R, a ∣ D a

theorem deriv_prec (D : Derivation ℚ R R) (hd : Preserves D)
    {a x : R} (h : a ∣ x) : a ∣ D x := by
  obtain ⟨y, rfl⟩ := h
  rw [D.leibniz, smul_eq_mul, smul_eq_mul]
  exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right (hd a) _)

theorem unit_step (i : ℕ) : IsUnit (((i+1 : ℕ) : R)) := by
  have hu : IsUnit (((i+1 : ℕ) : ℚ)) := isUnit_iff_ne_zero.mpr (by exact_mod_cast Nat.succ_ne_zero i)
  simpa using hu.map (algebraMap ℚ R)

theorem propagate (D : Derivation ℚ R R) (hp : Preserves D)
    (h : ℕ → R) (hd : TaylorRule D h)
    (q : Fin (d+1) → R) (hq : q (Fin.last d) = 1)
    (hz : ∀ i, i < d → read h q i = 0) (i : ℕ) :
    read h q d ∣ read h q i ∧ read h q d ∣ read h (residual D q) i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    constructor
    · cases i with
      | zero =>
        by_cases he : d = 0
        · subst d
          exact dvd_refl _
        · rw [hz 0 (by omega)]
          exact dvd_zero _
      | succ i =>
        apply (unit_step (R := R) (i+d)).dvd_mul_left.mp
        rw [equation D h hd q hq i]
        obtain ⟨hi, hu⟩ := ih i (by omega)
        exact dvd_sub (dvd_sub (deriv_prec D hp hi) (dvd_mul_of_dvd_right hi _)) hu
    · rcases lt_or_ge i d with hi|hi
      · exact residual_initial D h hd q hq hz i hi
      · exact lower_from_previous h q _ hq (residual_last D q) i hi _ ih

end OneDet
end KSFinal
