import ConicBase

namespace Conic
open MvPolynomial

variable {I : Type*} {p : ℕ} [Fact p.Prime]

theorem scalar (r : ℤ) (h : ¬(p:ℤ) ∣ r) :
    IsUnit (r : MvPolynomial I (ZMod p)) := by
  have hn : (r : ZMod p) ≠ 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd r p).not.mpr h
  simpa only [map_intCast] using (isUnit_iff_ne_zero.mpr hn).map
    (C : ZMod p →+* MvPolynomial I (ZMod p))

theorem coprime_test (L Q G : MvPolynomial I (ZMod p)) (r : ℤ) (hl : ¬ Q ∣ L)
    (e : (r: MvPolynomial I (ZMod p))*L = Q*G) :
    (p:ℤ) ∣ r := by
  by_contra h
  apply hl
  obtain ⟨u,hu⟩ := scalar (I:=I) r h
  rw [←hu] at e
  refine ⟨(↑u⁻¹ : MvPolynomial I (ZMod p))*G,?_⟩
  rw [mul_left_comm Q,←e,←mul_assoc,Units.inv_mul,one_mul]

theorem mod_step {N r : ℤ} (F Q L G : MvPolynomial I ℤ)
    (hp : (p:ℤ) ∣ N)
    (hq : reduce p Q ≠ 0) (hl : ¬ reduce p Q ∣ reduce p L)
    (e : (N : MvPolynomial I ℤ)*F = r*L + Q*G) :
    (p:ℤ) ∣ r ∧ (p : MvPolynomial I ℤ) ∣ G := by
  have hN := (ZMod.intCast_zmod_eq_zero_iff_dvd N p).mpr hp
  have hn : (N : MvPolynomial I (ZMod p)) = 0 := by
    rw [← map_intCast (C : ZMod p →+* MvPolynomial I (ZMod p)), hN, map_zero]
  have t := congrArg (reduce p (I:=I)) e
  rw [map_mul,map_intCast,hn,zero_mul,map_add,map_mul,map_mul,map_intCast] at t
  have hr := coprime_test _ _ (-reduce p G) r hl (by
    rw [mul_neg]
    exact eq_neg_of_add_eq_zero_left t.symm)
  have hv := (ZMod.intCast_zmod_eq_zero_iff_dvd r p).mpr hr
  rw [← map_intCast (C : ZMod p →+* MvPolynomial I (ZMod p)) r,
    hv,map_zero,zero_mul,zero_add] at t
  exact ⟨hr,exact_lift _ G ((mul_eq_zero.mp t.symm).resolve_left hq)⟩

end Conic
