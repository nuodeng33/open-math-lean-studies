import KSFinalRpProduct

namespace KSFinal
noncomputable section
namespace RamifiedPattern
open RamifiedJet

variable {K : Type} [Field K] {q n e a b m N H : ℕ}

theorem jet_nontrivial (K : Type) [Field K] (q : ℕ) : Nontrivial (Jet K q) := by
  have hn : (t K q)^0 ≠ 0 := by rw [ne_eq,monomial_zero]; omega
  exact ⟨_,_,hn⟩

theorem jet_local (K : Type) [Field K] (q : ℕ) : IsLocalRing (Jet K q) := by
  let _ := jet_nontrivial K q
  exact IsLocalRing.of_surjective' (jet K q) Ideal.Quotient.mk_surjective

theorem nil_t (K : Type) [Field K] (q : ℕ) (hn : 0 < n) :
    IsNilpotent (t K q ^ n) := by
  refine ⟨q+1,?_⟩
  rw [← pow_mul,monomial_zero]
  exact Nat.le_mul_of_pos_left _ hn

def constTerm (K : Type) [Field K] (q : ℕ) : K →+* Jet K q :=
  (jet K q).comp PowerSeries.C

theorem apart {s : Fin m → K} (hs : Function.Injective s) (q : ℕ)
    {i j : Fin m} (hne : i ≠ j) :
    IsUnit (constTerm K q (s i) - constTerm K q (s j)) := by
  rw [← map_sub]
  exact (isUnit_iff_ne_zero.2 (sub_ne_zero.mpr (hs.ne hne))).map _

theorem other_unit {R : Type*} [CommRing R] [IsLocalRing R]
    {z a b : R} (hab : IsUnit (a - b)) (ha : ¬ IsUnit (z - a)) : IsUnit (z - b) := by
  have hz : IsUnit (-(z-a)+(z-b)) := by
    rw [show -(z-a)+(z-b) = a-b by ring]
    exact hab
  exact (IsLocalRing.isUnit_or_isUnit_of_isUnit_add hz).resolve_left
    (fun hn => ha ((IsUnit.neg_iff _).1 hn))

theorem unit_factor {R : Type*} [CommRing R] {x y : R} (hx : IsUnit x)
    (hy : IsNilpotent y) (p : ℕ) : IsUnit (x^p - y) := by
  rw [sub_eq_add_neg]
  exact hy.neg.isUnit_add_left_of_commute (hx.pow _) (mul_comm _ _)

end RamifiedPattern
end
end KSFinal
