import SevenEqualityRatio

/-! Degree saturation excludes a factor of the discriminant and fixes both pairs of coefficients. -/
namespace Chapter10.SevenEquality
open Polynomial
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 1800000
variable {s : Finset ℝ} {p a b f g d c e : ℝ[X]} {u v : ℝ}

theorem excludes_loss (h : OnList s (f^2-a^2*d)) (ne : f^2-a^2*d ≠ 0)
    (deg : p.natDegree=2) (hf : f=p*c+C u*d)
    (hpa : ∀ t∈s, eval t p=0 → eval t a=0) : ¬ p ∣ d := by
  intro hpd
  have cover : ∀ t∈s, eval t p ≠ 0 := fun t ht h0 => h.no_zero ne ht (hpa t ht h0)
  have hp : p ∣ f := by rw [hf];exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right hpd _)
  apply h.excludes ne deg cover
  rw [sq]
  exact dvd_sub (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right hpd _)

theorem pin (h₁ : OnList s (f^2-a^2*d)) (h₂ : OnList s (g^2-b^2*d))
    (nz : f^2-a^2*d ≠ 0 ∨ g^2-b^2*d ≠ 0) (cross : a*g = b*f)
    (hs : s.Nonempty) (deg : p.natDegree=2)
    (hf : f=p*c+C u*d) (hg : g=p*e+C v*d)
    (control : p ∣ a*b → p ∣ d)
    (zero : ∀ t∈s, eval t p=0 → eval t a=0 ∧ eval t b=0) :
    ¬ p ∣ d ∧ f^2-a^2*d ≠ 0 ∧ g^2-b^2*d ≠ 0 ∧
    (∀ t∈s, eval t p ≠ 0 ∧ eval t a ≠ 0 ∧ eval t b ≠ 0 ∧
      eval t (derivative (f^2-a^2*d)) ≠ 0 ∧ eval t (derivative (g^2-b^2*d)) ≠ 0) ∧
    ∃ k : ℝ, k ≠ 0 ∧ b=C k*a ∧ g=C k*f ∧ v=k*u ∧ e=C k*c ∧
      g^2-b^2*d=C k^2*(f^2-a^2*d) := by
  have hpd : ¬ p ∣ d := by
    rcases nz with h|h
    · exact excludes_loss h₁ h deg hf (fun t ht hp => (zero t ht hp).1)
    · exact excludes_loss h₂ h deg hg (fun t ht hp => (zero t ht hp).2)
  have na : a ≠ 0 := by
    intro h
    apply hpd
    apply control
    rw [h,zero_mul]
    exact dvd_zero _
  have nb : b ≠ 0 := by
    intro h
    apply hpd
    apply control
    rw [h,mul_zero]
    exact dvd_zero _
  have comb : a^2*(g^2-b^2*d)=b^2*(f^2-a^2*d) := by
    linear_combination (a*g+b*f)*cross
  have n₁ : f^2-a^2*d ≠ 0 := by
    intro h
    rw [h,mul_zero] at comb
    exact (nz.resolve_left (not_not.mpr h)) ((mul_eq_zero.mp comb).resolve_left (pow_ne_zero 2 na))
  have n₂ : g^2-b^2*d ≠ 0 := by
    intro h
    rw [h,mul_zero] at comb
    exact n₁ ((mul_eq_zero.mp comb.symm).resolve_left (pow_ne_zero 2 nb))
  have ha (t) (ht:t∈s) := h₁.no_zero n₁ ht
  have hb (t) (ht:t∈s) := h₂.no_zero n₂ ht
  refine ⟨hpd,n₁,n₂,fun t ht => ⟨fun e => ha t ht (zero t ht e).1,ha t ht,hb t ht,
    h₁.simple n₁ ht,h₂.simple n₂ ht⟩,?_⟩
  obtain ⟨k,hk,kb⟩ := cross_scale h₁ h₂ n₁ n₂ cross hs
  have kg : g = C k*f := by
    rw [kb] at cross
    apply mul_left_cancel₀ na
    rw [cross]
    ring
  have hrel : C (v-k*u) * d = p * (C k*c-e) := by
    rw [hf,hg] at kg
    rw [map_sub,map_mul]
    linear_combination kg
  have kv : v=k*u := by
    by_contra nh
    have hp : p ∣ C (v-k*u)*d := ⟨_,hrel⟩
    have hp' : p ∣ C (v-k*u)⁻¹ * (C (v-k*u)*d) := dvd_mul_of_dvd_right hp _
    rw [←mul_assoc,←map_mul,inv_mul_cancel₀ (sub_ne_zero.mpr nh),map_one,one_mul] at hp'
    exact hpd hp'
  have ke : e=C k*c := by
    have np : p ≠ 0 := by rintro rfl; simp at deg
    rw [kv,sub_self,map_zero,zero_mul] at hrel
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hrel.symm).resolve_left np)).symm
  exact ⟨k,hk,kb,kg,kv,ke,by rw [kg,kb];ring⟩

#print axioms pin
end
end Chapter10.SevenEquality
