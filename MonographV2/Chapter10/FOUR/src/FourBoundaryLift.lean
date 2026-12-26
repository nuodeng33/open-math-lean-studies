import FourBoundaryActual
open Polynomial Filter Set
open scoped Topology
namespace MF01.FourBoundary

noncomputable def actualAlpha (j : Fin 7 → ℝ) (b a : ℝ) : ℝ :=
  (trialH j b a).coeff 3 -
  (trialH j b a).coeff 6 * (trialH j b a).coeff 5 / 2
noncomputable def actualR (k : Fin 6 → ℝ) (b a : ℝ) : ℝ[X] :=
  C ((8*a/b)^2) * trialK k a
noncomputable def actualZ (j : Fin 7 → ℝ) (k : Fin 6 → ℝ) (b a : ℝ) : ℝ :=
  (actualR k b a).coeff 3 - (trialH j b a).coeff 6 * (actualR k b a).coeff 5 / 2

theorem alpha_actual (j : Fin 7 → ℝ) (b a : ℝ) (ha : a ≠ 0) :
    actualAlpha j b a = a^5 * alphaBar j b a⁻¹ := by
  obtain ⟨h6,h5,h3⟩ := trialH_normalized j b a ha
  rw [actualAlpha,h6,h5,h3,alphaBar]
  ring

theorem z_actual (j : Fin 7 → ℝ) (k : Fin 6 → ℝ) (b a : ℝ) (ha : a ≠ 0) :
    actualZ j k b a = (8*a/b)^2*a^2 * zBar j k b a⁻¹ := by
  obtain ⟨h6,_,_⟩ := trialH_normalized j b a ha
  obtain ⟨r3,r5⟩ := trialK_normalized k a ha
  rw [actualZ,actualR,coeff_C_mul,coeff_C_mul,h6,r3,r5,zBar]
  ring

theorem R_six_zero (k : Fin 6 → ℝ) (b a : ℝ) :
    (actualR k b a).coeff 6 = 0 := by
  simp only [actualR, trialK, Fin.sum_univ_succ, coeff_add, coeff_C_mul, coeff_X_add_C_pow]
  norm_num [Nat.choose]

theorem normalized_eventual_sign (j : Fin 7 → ℝ) (k : Fin 6 → ℝ) (b : ℝ)
    (hk : k 5 ≠ 0) :
    ∀ᶠ u : ℝ in 𝓝 0, 0 < alphaBar j b u ∧ 0 < zBar j k b u * k 5 := by
  obtain ⟨hA,hZ⟩ := boundary_normalized_limits j k b
  have hAk : ∀ᶠ u in 𝓝 (0:ℝ), alphaBar j b u ∈ Ioi 0 :=
    hA (Ioi_mem_nhds (by norm_num))
  have hZk : Tendsto (fun u => zBar j k b u*k 5) (𝓝 0) (𝓝 ((24*k 5)*k 5)) :=
    hZ.mul_const _
  have hzpos : 0 < (24*k 5)*k 5 := by nlinarith [sq_pos_of_ne_zero hk]
  have hzEv := hZk (Ioi_mem_nhds hzpos)
  filter_upwards [hAk,hzEv] with u ha hz
  exact ⟨ha,hz⟩

theorem actual_positive_root (j : Fin 7 → ℝ) (k : Fin 6 → ℝ) (b a : ℝ)
    (hb : b ≠ 0) (ha : a ≠ 0)
    (hak : 0 < a*k 5) (hA : 0 < alphaBar j b a⁻¹)
    (hZ : 0 < zBar j k b a⁻¹ * k 5) :
    ∃ s t e F G : ℝ, 0 < e ∧
      actualAlpha j b a = -2*s*t ∧
      (actualR k b a).coeff 6 = -2*e*F ∧
      (actualR k b a).coeff 5 = -2*e*G ∧
      actualZ j k b a = actualAlpha j b a*e^2-2*F*G := by
  have hq : 0 < actualZ j k b a * actualAlpha j b a := by
    rw [alpha_actual j b a ha,z_actual j k b a ha]
    have hx : 0 < a * zBar j k b a⁻¹ := by
      rcases mul_pos_iff.mp hak with ⟨h1,h2⟩ | ⟨h1,h2⟩
      · exact mul_pos h1 ((mul_pos_iff.mp hZ).resolve_right (by intro h; linarith)).1
      · exact mul_pos_of_neg_of_neg h1 ((mul_pos_iff.mp hZ).resolve_left (by intro h; linarith)).1
    have hy : 0 < (8*a/b)^2 := sq_pos_of_ne_zero (div_ne_zero (mul_ne_zero (by norm_num) ha) hb)
    have hz : 0 < a^2 := sq_pos_of_ne_zero ha
    calc
      _ = (8*a/b)^2 * a^2 * (a^2)^2 * (a*zBar j k b a⁻¹) * alphaBar j b a⁻¹ := by ring
      _ > 0 := by positivity
  have hy : 0 < actualZ j k b a / actualAlpha j b a := by
    exact div_pos_iff.mpr (mul_pos_iff.mp hq)
  have hne : actualAlpha j b a ≠ 0 := by
    intro h; rw [h, mul_zero] at hq; exact (lt_irrefl _ hq)
  apply chart_lift_positive_root _ _ _ _ _ hy
  rw [R_six_zero]
  field_simp
  ring

#print axioms alpha_actual
#print axioms z_actual
#print axioms R_six_zero
#print axioms normalized_eventual_sign
#print axioms actual_positive_root
end MF01.FourBoundary
