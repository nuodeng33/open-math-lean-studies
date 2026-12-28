module

public import PencilTwist.Integers
public import PencilTwist.OddTransfer
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.CharP.Algebra

@[expose] public section

/-! The four-variable form over the actual independent label field. -/
namespace MultiplicationBudget.PencilTwist
noncomputable section
set_option maxHeartbeats 1800000

theorem fractions_anisotropic (R K : Type*) [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (h : ∀ x y u v : R, 10*(x^2 - 3*y^2) = 3*(u^2 - 2*v^2) →
      x = 0 ∧ y = 0 ∧ u = 0 ∧ v = 0) : Anisotropic K := by
  intro x y u v he
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors R) (![x,y,u,v] : Fin 4 → K)
  let r := algebraMap R K d.val
  have hn : r ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (mem_nonZeroDivisors_iff_ne_zero.mp d.property)
  obtain ⟨a,ha⟩ := hd 0
  obtain ⟨b,hb⟩ := hd 1
  obtain ⟨c,hc⟩ := hd 2
  obtain ⟨e,hv⟩ := hd 3
  rw [Algebra.smul_def] at ha hb hc hv
  change algebraMap R K a = r*x at ha
  change algebraMap R K b = r*y at hb
  change algebraMap R K c = r*u at hc
  change algebraMap R K e = r*v at hv
  have q : 10*(a^2 - 3*b^2) = 3*(c^2 - 2*e^2) := by
    apply IsFractionRing.injective R K
    simp only [map_mul,map_ofNat,map_sub,map_pow,ha,hb,hc,hv]
    linear_combination r^2 * he
  obtain ⟨rfl,rfl,rfl,rfl⟩ := h a b c e q
  rw [map_zero] at ha hb hc hv
  exact ⟨(mul_eq_zero.mp ha.symm).resolve_left hn,(mul_eq_zero.mp hb.symm).resolve_left hn,
    (mul_eq_zero.mp hc.symm).resolve_left hn,(mul_eq_zero.mp hv.symm).resolve_left hn⟩

theorem rational_anisotropic : Anisotropic ℚ :=
  fractions_anisotropic ℤ ℚ MF25.QuarterAnisotropic.only_zero

theorem pure_anisotropic (ι : Type*) :
    Anisotropic (FractionRing (MvPolynomial ι ℚ)) := by
  apply fractions_anisotropic (MvPolynomial ι ℚ)
  intro x y u v h
  have hs (a : ι → ℚ) : MvPolynomial.eval a x = 0 ∧ MvPolynomial.eval a y = 0 ∧
      MvPolynomial.eval a u = 0 ∧ MvPolynomial.eval a v = 0 := by
    apply rational_anisotropic
    simpa only [map_mul,map_sub,map_ofNat,map_pow] using congrArg (MvPolynomial.eval a) h
  refine ⟨MvPolynomial.funext fun a => ?_,MvPolynomial.funext fun a => ?_,
    MvPolynomial.funext fun a => ?_,MvPolynomial.funext fun a => ?_⟩
  · rw [(hs a).1,map_zero]
  · rw [(hs a).2.1,map_zero]
  · rw [(hs a).2.2.1,map_zero]
  · rw [(hs a).2.2.2,map_zero]

theorem subfield_anisotropic {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (h : Anisotropic L) : Anisotropic K := by
  intro x y u v he
  have hs := h (f x) (f y) (f u) (f v)
    (by simpa only [map_mul,map_sub,map_ofNat,map_pow] using congrArg f he)
  simpa only [map_eq_zero_iff f f.injective] using hs

theorem labels_anisotropic {ι E : Type*} [Field E] [Algebra ℚ E] (y : ι → E)
    (hy : AlgebraicIndependent ℚ y) :
    Anisotropic ↥(IntermediateField.adjoin ℚ (Set.range y)) :=
  subfield_anisotropic hy.reprField.toRingHom (pure_anisotropic ι)

theorem labels_odd_anisotropic {ι E : Type*} [Field E] [Algebra ℚ E]
    (y : ι → E) (hy : AlgebraicIndependent ℚ y)
    (ho : Odd (Module.finrank ↥(IntermediateField.adjoin ℚ (Set.range y)) E)) :
    Anisotropic E := by
  let K := ↥(IntermediateField.adjoin ℚ (Set.range y))
  let : FiniteDimensional K E := FiniteDimensional.of_finrank_pos (by
    obtain ⟨m,hm⟩ := ho
    change 0 < Module.finrank ↥(IntermediateField.adjoin ℚ (Set.range y)) E
    omega)
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  exact anisotropic_odd (labels_anisotropic y hy) ho

#print axioms pure_anisotropic
#print axioms labels_odd_anisotropic
end
end MultiplicationBudget.PencilTwist
