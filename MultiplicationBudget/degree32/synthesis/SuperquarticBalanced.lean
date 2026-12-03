import Mathlib.Tactic

/-! Obstructions in the two-colour angular equations of the ordered B map. -/
namespace MF25.SuperquarticBalanced

variable {F : Type*} [Field F] [CharZero F]

/-- The three homogeneous cubic coefficients cannot vanish simultaneously,
including both vanishing prefix directions. -/
theorem low_cubic_vector (a b : F) :
    ¬ (a = 0 ∧ b = 0 ∧ 3 * a * b + 2 = 0) := by
  rintro ⟨rfl, rfl, h⟩
  norm_num at h

/-- Degree estimates from slots 9, 11 and {3,5,6} exclude unbounded theta. -/
theorem no_theta_escape (u v t : ℤ) (ht : 0 < t)
    (h9 : v + t ≤ 2 * max u t)
    (h11 : u ≤ t → v = 2 * t)
    (hlow : t < u → 3 * u ≤ max (2 * u + t) (v + u)) : False := by
  by_cases h : u ≤ t
  · rw [max_eq_right h] at h9
    have hv := h11 h
    omega
  · have h' : t < u := lt_of_not_ge h
    rw [max_eq_left h'.le] at h9
    have hh := hlow h'
    rcases le_max_iff.mp hh with ha | ha <;> omega

private def f (u v : F) := 24*u^3-42*u-24*v+6
private def g (u v : F) := 84*u^2+48*u*v-44*u-8*v+1

/-- When the two residue directions have unequal rates, their two opposite
limits of the ninth row are separately inconsistent. -/
theorem unequal_head_limits (u v : F) (hf : f u v=0) (hg : g u v=0)
    (hh : 12*u^2+36*u+20*v-3=0 ∨ 60*u+24*v-6=0) : False := by
  unfold f at hf
  unfold g at hg
  rcases hh with h | h
  · have bad : (628656 : F)=0 := by
      linear_combination (367560*u^2-3018*u+262933)*hf +
        (306300*u^2+206790*u+11916)*hg -
        6*(122520*u^3-11216*u^2-8416*u-53381)*h
    norm_num at bad
  · have bad : (1176 : F)=0 := by
      linear_combination 3*(-810*u-261)*hf +
        3*(-540*u^2+6*u-392)*hg +
        (3240*u^3-576*u^2-72*u-1175)*h
    norm_num at bad

/-- The open exponent band M^3 << q in terms of the two gap pole orders. -/
theorem gap_band (a b c : ℤ) (hq : 2*c = a+b) :
    3*(a-c)<c ↔ a<2*b := by omega

/-- In the singular prefix chart, the strong low row bounds the constant
shift. The weak mixed coefficient lies in the maximal ideal. -/
theorem no_singular_escape (u v : ℤ) (hu : 0 < u) (hstrong : v ≤ 2*u)
    (hweak : 3*u ≤ max (2*u) (u+v-1)) : False := by
  rcases le_max_iff.mp hweak with h | h <;> omega

#print axioms no_singular_escape
#print axioms low_cubic_vector
#print axioms no_theta_escape
#print axioms unequal_head_limits
#print axioms gap_band
end MF25.SuperquarticBalanced
