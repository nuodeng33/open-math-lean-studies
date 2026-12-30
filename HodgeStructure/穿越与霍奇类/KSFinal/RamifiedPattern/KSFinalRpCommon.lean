import KSFinalRpInterpolate

namespace KSFinal
noncomputable section
namespace RamifiedPattern
open RamifiedJet

variable {K : Type} [Field K] {q n e a b m N H : ℕ}
open scoped Classical
open SpectralMenu StructureCompetition SupportChoice

variable {A : Fin m → Finset (Fin n)} {β : Fin m → K} {k : ℕ}
variable {l : Table m n → K} {r : ℕ}

/-- No input table is passed to the polynomial system itself. -/
def common (l : Table m n → K) (β : Fin m → K) (N r : ℕ)
    (i : Fin n) (z u v : Jet K q) : Jet K q :=
  ∏ j : Fin m, let w := z - constTerm K q (β j)
                let y := u ^ N
                w ^ span m - y + joint (constTerm K q) (column l i j) N r u v *
                  (1 - w ^ period j - w ^ (span m - period j) + y)

theorem switch {R : Type*} [CommRing R] (on : Prop) [Decidable on] (j : Fin m)
    (w y : R) :
    w ^ span m - y + (if on then y else 0) *
       (1 - w ^ period j - w ^ (span m - period j) + y) = piece on j w y := by
  by_cases h : on
  · rw [piece,ite_eq_left h,ite_eq_left h]
    have hp : w ^ period j * w ^ (span m - period j) = w ^ span m := by
      rw [←pow_add, Nat.add_sub_of_le (by unfold period span; omega)]
    linear_combination -hp
  · rw [piece,ite_eq_right h,ite_eq_right h,zero_mul,add_zero]

theorem common_row (hl : Function.Injective l)
    (ht : r * Fintype.card (Table m n) ≤ N) (i : Fin n) (z u : Jet K q)
    (A : Table m n) :
    common l β N r i z u (constTerm K q (l A) * u ^ r) = row A β i z (u ^ N) := by
  unfold common row
  apply Finset.prod_congr rfl
  intro j _
  have hd : ∀ d ∈ (column l i j).support, r*d ≤ N := fun _ h =>
    (Nat.mul_le_mul_left r (weight hl i j h).le).trans ht
  have hv := on_curve (constTerm K q) (column l i j) hd u (l A)
  rw [unpack hl,digit] at hv
  have hv' : joint (constTerm K q) (column l i j) N r u
      (constTerm K q (l A) * u ^ r) = if i ∈ A j then u ^ N else 0 := by
    rw [hv]
    split <;> simp
  simpa only [hv'] using switch (i ∈ A j) j (z - constTerm K q (β j)) (u ^ N)

end RamifiedPattern
end
end KSFinal
