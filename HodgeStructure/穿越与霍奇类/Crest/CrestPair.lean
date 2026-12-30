import CrestDigits

namespace LocalArity
open Polynomial Finset
noncomputable section
variable {R : Type*} [CommRing R] {x y : R} {n : ℕ}

theorem adjacent (hn : 0 < n) (x y : R) (I : Ideal R) :
    pair x y ≤ coefficients (relations (powers x y n) I) := by
  let i : Fin (n+1) := ⟨0,by omega⟩
  let j : Fin (n+1) := ⟨1,by omega⟩
  have hne : i ≠ j := by simp [i,j]
  let r : Fin (n+1) → R := Pi.single i y - Pi.single j x
  have hr : r ∈ relations (powers x y n) I := by
    change read (powers x y n) (Pi.single i y - Pi.single j x) ∈ I
    rw [read_sub,read_single,read_single]
    simp only [powers,i,j,Nat.sub_zero,pow_zero,mul_one,pow_one]
    rw [←mul_assoc x,←pow_succ',Nat.sub_add_cancel hn]
    rw [mul_comm,sub_self]
    exact I.zero_mem
  apply sup_le
  · apply Ideal.span_le.mpr
    apply Set.singleton_subset_iff.mpr
    have hh := entry hr j
    simpa [r,hne.symm] using hh
  · apply Ideal.span_le.mpr
    apply Set.singleton_subset_iff.mpr
    have hh := entry hr i
    simpa [r,hne] using hh

theorem two_generated [IsDomain R] (hx : Prime x) (hy : ¬ x ∣ y) (hn : 0 < n)
    {I : Ideal R} (hI : I ≤ pair x y ^ (n+1)) :
    coefficients (relations (powers x y n) I) = pair x y :=
  le_antisymm (powers_test hx hy hI) (adjacent hn _ _ _)

theorem relation_read [IsDomain R] (hx : Prime x) (hy : ¬ x ∣ y) (hn : 0 < n)
    {I : Ideal R} (hI : I ≤ pair x y ^ (n+1)) {v : Option (Fin (n+1)) → R}
    (hv : v ∈ relations (opposite (powers x y n)) I) :
    v ∈ localRows (relations (opposite (powers x y n)) I) (n+1) ↔ v none ∈ pair x y := by
  rw [opposite_space] at hv ⊢
  rw [←two_generated hx hy hn hI]
  simpa only [proper,Fintype.card_fin] using exact_test hv

end
end LocalArity
