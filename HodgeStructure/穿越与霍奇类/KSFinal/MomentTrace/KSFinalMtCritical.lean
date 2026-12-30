import KSFinalMtMotion

namespace KSFinal
namespace MomentTrace



open RamifiedJet MvPolynomial

variable {K : Type*} [Field K] {n j s h : ℕ}

/-- A genuine collection of signed evaluations, with arbitrarily many
distinct central points, attains the contact threshold exactly. -/
theorem motion_iff (K : Type*) [Field K] (j n : ℕ) (hs : h ≤ s) :
    (∀ f g : Fin h → MvPolynomial (Option (Fin s)) (Jet K n),
      (Matrix.of fun i l => motion (t K n ^ j) (f i * g l)).det = 0)
      ↔ n < j * h := by
  have hv : (t K n ^ j) ^ Fintype.card (Fin h) = 0 ↔ n < j*h := by
    rw [← pow_mul, Fintype.card_fin, monomial_zero]
  constructor
  · intro hall
    by_contra hn
    have hh := mt hv.mp hn
    obtain ⟨f, g, hm⟩ := motion_visible _ hh (Fin.castLEEmb hs)
    exact hm (hall f g)
  · intro hn f g
    exact motion_zero _ (hv.mpr hn) f g

/-- The coefficient of order j on the lower truncation sees a full
identity matrix even when every h-minor of the higher test vanishes. -/
theorem motion_low (K : Type*) [Field K] (j : ℕ) (i l : Fin s) :
    topCoeff K j (motion (t K j ^ j) ((X none * X (some i)) * X (some l))) =
      if i = l then 1 else 0 := by
  rw [motion_entry]
  split
  · rw [t, ← map_pow, top_apply, PowerSeries.coeff_X_pow, ite_eq_left rfl]
  · exact map_zero _

theorem hidden_identity (K : Type*) [Field K] (hj : j ≤ n)
    (hd : n < j*h) (hs : h ≤ s) :
    (∀ f g : Fin h → MvPolynomial (Option (Fin s)) (Jet K n),
      (Matrix.of fun i l => motion (t K n ^ j) (f i * g l)).det = 0) ∧
    (Matrix.of fun i l : Fin s => topCoeff K j
      (motion (t K j ^ j) ((X none * X (some i)) * X (some l)))) =
        (1 : Matrix (Fin s) (Fin s) K) ∧
    shorter K hj (t K n ^ j) ≠ 0 := by
  refine ⟨(motion_iff K j n hs).mpr hd, ?_, ?_⟩
  · ext i l
    rw [Matrix.of_apply, motion_low, Matrix.one_apply]
  · rw [t, ← map_pow, shorter_jet, map_pow]
    exact (monomial_zero K j j).not.mpr (Nat.lt_irrefl j)

end MomentTrace
end KSFinal
