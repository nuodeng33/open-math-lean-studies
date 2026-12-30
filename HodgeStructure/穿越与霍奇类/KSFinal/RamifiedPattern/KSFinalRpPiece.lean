import KSFinalRpPeriods

namespace KSFinal
noncomputable section
namespace RamifiedPattern
open RamifiedJet

variable {K : Type} [Field K] {q n e a b m N H : ℕ}

def piece {R : Type*} [CommRing R] (on : Prop) [Decidable on] (j : Fin m) (x y : R) : R :=
  if on then (x ^ period j - y) * (x ^ (span m - period j) - y)
  else x ^ span m - y

theorem same_centre {R : Type*} [CommRing R] (on : Prop) [Decidable on]
    (j : Fin m) (x : R) : piece on j x 0 = x ^ span m := by
  unfold piece
  split
  · rw [sub_zero,sub_zero,← pow_add,Nat.add_sub_of_le (by unfold period span; omega)]
  · exact sub_zero _

theorem piece_unit {R : Type*} [CommRing R] {x y : R} (hx : IsUnit x)
    (hy : IsNilpotent y) (on : Prop) [Decidable on] (j : Fin m) :
    IsUnit (piece on j x y) := by
  unfold piece
  split
  · exact (unit_factor hx hy _).mul (unit_factor hx hy _)
  · exact unit_factor hx hy _

theorem piece_root (K : Type) [Field K] (on : Prop) [Decidable on] (j : Fin m)
    (hn : GoodOrder m N) (he : 0 < e) (hm : e ≤ 2*m) (hq : e*N+e*N ≤ q) :
    (∃ x : Jet K q, piece on j x (t K q ^ (e*N)) = 0) ↔ on ∧ e = period j := by
  have h1 : ¬ span m ∣ e*N := long_period hn he hm (by unfold span; omega) le_rfl
  have h2 : ¬ span m - period j ∣ e*N := long_period hn he hm
    (by unfold period span; omega) (Nat.sub_le _ _)
  by_cases h : on
  · simp only [piece,ite_eq_left h]
    rw [product_iff K hq,period_exact hn he hm]
    simp [h,h2]
  · simp only [piece,ite_eq_right h,sub_eq_zero]
    rw [root_iff K (by omega : e*N ≤ q)]
    simp [h,h1]

end RamifiedPattern
end
end KSFinal
