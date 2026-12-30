import KSFinalMtLength

namespace KSFinal
namespace MomentTrace



open RamifiedJet PowerSeries Module

variable {K B U : Type*} [Field K] {n j : ℕ}
variable [CommRing B] [Algebra K B] [Algebra (Jet K j) B] [IsScalarTower K (Jet K j) B]

noncomputable def tick (K B : Type*) [Field K] (j : ℕ) [CommRing B] [Algebra K B]
    [Algebra (Jet K j) B] [IsScalarTower K (Jet K j) B] : Module.End K B :=
  t K j • (1 : Module.End K B)

theorem tick_apply (x : B) :
    tick K B j x = t K j • x := rfl

theorem tick_zero : tick K B j ^ (j+1) = 0 := by
  have hh (l : ℕ) (x : B) : (tick K B j ^ l) x = t K j ^ l • x := by
    induction l with
    | zero => simp [Algebra.smul_def]
    | succ l ih =>
      rw [pow_succ', mul_apply_eq_comp, tick_apply, ih, pow_succ']
      simp only [Algebra.smul_def, map_mul, mul_assoc]
  ext x
  rw [hh, (monomial_zero K j (j+1)).mpr (by omega), LinearMap.zero_apply]
  simp [Algebra.smul_def]

theorem kill_tick (x : B) :
    (LinearMap.range (tick K B j)).mkQ (t K j • x) = 0 := by
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact ⟨x, rfl⟩

theorem top_scalar (hle : j ≤ n) (a : Jet K j) (x : B) :
    (LinearMap.range (tick K B j)).mkQ (a • x) =
      topCoeff K j (a * shorter K hle (t K n ^ j)) •
        (LinearMap.range (tick K B j)).mkQ x := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  change (LinearMap.range (tick K B j)).mkQ (jet K j f • x) =
    topCoeff K j (jet K j f * shorter K hle (t K n ^ j)) • (LinearMap.range (tick K B j)).mkQ x
  rw [residue_top]
  have hc : jet K j (C (coeff 0 f)) = algebraMap K (Jet K j) (coeff 0 f) := by
    change jet K j _ = jet K j (algebraMap K K⟦X⟧ _)
    rw [PowerSeries.algebraMap_apply]
    rfl
  have hd : X ∣ f - C (coeff 0 f) := by
    rw [X_dvd_iff, map_sub, constantCoeff_C, coeff_zero_eq_constantCoeff_apply, sub_self]
  obtain ⟨g,hg⟩ := hd
  have e := sub_eq_iff_eq_add.mp hg
  conv => lhs; rw [e]
  rw [map_add, map_mul, hc]
  have e' : (jet K j X * jet K j g + algebraMap K (Jet K j) (coeff 0 f)) • x =
      t K j • (jet K j g • x) + coeff 0 f • x := by
    simp only [Algebra.smul_def, t, map_add, map_mul, add_mul, mul_assoc,
      ← IsScalarTower.algebraMap_apply K (Jet K j) B]
  rw [e', map_add, kill_tick, zero_add, map_smul]

theorem jet_length [FiniteDimensional K B] (hle : j ≤ n) (r : ℕ)
    (hdepth : j * (r+1) ≤ n)
    (ℓ : B →ₗ[Jet K j] Jet K j)
    (hℓ : ∀ y, (∀ x, ℓ (x * y) = 0) → y = 0)
    (p : U → B) (hp : Function.Surjective p) (H : U → U → Jet K n)
    (hH : ∀ u v, shorter K hle (H u v) = ℓ (p u * p v))
    (hm : ∀ f g : Fin (r+1) → U, (Matrix.of fun i l => H (f i) (g l)).det = 0) :
    finrank K B ≤ (j+1) * r := by
  refine (length_coker (tick K B j) (j+1) tick_zero).trans ?_
  apply Nat.mul_le_mul_left
  have ht : IsNilpotent (t K n) := ⟨n+1, (monomial_zero K n _).mpr (by omega)⟩
  have hs : t K n ^ (j * (r+1)) ≠ 0 := by
    rw [Ne, monomial_zero]
    exact not_lt.mpr hdepth
  exact top_bound (shorter K hle) _ j r ht (shorter_kernel hle) hs
    (topCoeff K j) ℓ top_faithful hℓ p hp H hH _
    (LinearMap.range (tick K B j)).mkQ_surjective (top_scalar hle) hm

end MomentTrace
end KSFinal
