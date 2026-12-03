import Mathlib.Tactic

namespace MF25.SuperquarticCollar

/-- One angular exponent unit is the pole order of the cubic perturbation.
The hypotheses are the degree bounds from the eleven, nine and mixed low rows. -/
theorem escape_box (a u v t : ℤ) (ha : 0 < a) (hu : 0 ≤ u) (ht : 0 ≤ t)
    (hi : v ≤ max (2*t) (a+max u t))
    (htop : a+max u t < 2*t → v = 2*t)
    (hn : a < t → v+t ≤ a+2*max u t)
    (hl : a+t < u → 3*u ≤ a+v+u) :
    t ≤ 3*a ∧ u ≤ 4*a ∧ v ≤ 6*a := by
  have ht' : t ≤ 3*a := by
    by_contra! big
    have hh := hn (by omega)
    by_cases ex : a+t < u
    · rw [max_eq_left (by omega)] at hh
      have hh' := hl ex
      omega
    · have bound : max u t ≤ a+t := max_le (by omega) (by omega)
      have e := htop (by omega)
      omega
  have hu' : u ≤ 4*a := by
    by_contra! big
    have e := hl (by omega)
    have hm₀ : max u t = u := max_eq_left (by omega)
    rw [hm₀] at hi
    rcases le_max_iff.mp hi with h | h <;> omega
  have hm : max u t ≤ 4*a := max_le hu' (by omega)
  exact ⟨ht',hu',max_le (by omega) (by omega) |> le_trans hi⟩

/-- Translation of the two absolute-value tests to the original gap orders. -/
theorem original_exponents (bₛ b𝓌 q m a s : ℤ)
    (hq : 2*q=bₛ+b𝓌) (hm : m=bₛ-q) (ha : a=3*m-q) :
    (34*a<m ∧ 32*a+m+s<q) ↔
      (67*bₛ<135*b𝓌 ∧ s+32*(bₛ-2*b𝓌)<b𝓌) := by omega

#print axioms escape_box
#print axioms original_exponents
end MF25.SuperquarticCollar
