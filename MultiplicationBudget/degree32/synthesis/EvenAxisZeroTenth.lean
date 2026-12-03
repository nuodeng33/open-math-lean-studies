import Mathlib.Tactic

namespace MF25.EvenAxisZeroTenth

/-- Two affine remainder rows have a unique t on either unit-pivot chart. -/
theorem two_rows {K : Type*} [Field K] (f g a b : K) (hf : f ≠ 0) :
    (∃! t : K, f*t+a=0 ∧ g*t+b=0) ↔ f*b-g*a=0 := by
  constructor
  · rintro ⟨t,⟨h,k⟩,_⟩
    linear_combination f*k-g*h
  · intro h
    refine ⟨-a/f, ⟨?_,?_⟩, ?_⟩
    · field_simp
      ring
    · field_simp
      linear_combination h
    · intro t ht
      apply (eq_div_iff hf).mpr
      linear_combination ht.1

/-- Keeping the n=0 chart imposes precisely the two missing sextic slots
observed by dividing the monomial by the marked divisor. -/
theorem recovered_slots {R : Type*} [CommRing R] (h3 h4 h5 j3 j4 j5 k3 k4 k5 t : R)
    (hh : h3=h4) (hl : h5=0) :
    ((k3-t*j3+t^2*h3)-(k4-t*j4+t^2*h4),k5-t*j5+t^2*h5)
      = ((k3-k4)-(j3-j4)*t,k5-j5*t) := by
  rw [hh,hl]
  congr 1 <;> ring

#print axioms two_rows
#print axioms recovered_slots
end MF25.EvenAxisZeroTenth
