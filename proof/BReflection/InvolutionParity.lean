module

public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.RamificationInertia.Basic
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-! Prime weights, involutions and the two residue calculations for
the displacement pencils. The uniformizer may change sign. -/
namespace MultiplicationBudget.BReflection
noncomputable section
set_option maxHeartbeats 1400000

theorem normalization_mass (A K L : Type) [CommRing A] [Field K] [Field L]
    [Algebra A K] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
    [IsDomain A] [IsPrincipalIdealRing A] [IsFractionRing A K]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] (p : Ideal A) [p.IsPrime] :
    ∃ inst : Fintype (p.primesOver (integralClosure A L)),
      letI := inst
      (∑ q : p.primesOver (integralClosure A L),
        q.val.ramificationIdx A * q.val.inertiaDeg A) = Module.finrank K L := by
  classical
  let C := integralClosure A L
  let : Module.IsTorsionFree A L := .trans_faithfulSMul A K L
  let : Module.Finite A C := IsIntegralClosure.finite A K L C
  let : Module.Free A C := IsIntegralClosure.module_free A K L C
  let inst : Fintype (p.primesOver C) := (Algebra.QuasiFinite.finite_primesOver (S:=C) p).fintype
  refine ⟨inst,?_⟩
  exact (Ideal.sum_ramification_inertia_eq_finrank p C).trans (IsIntegralClosure.rank A K L C)

theorem even_weight_sum {ι : Type*} (s : Finset ι) (g : ι → ι) (w : ι → ℕ)
    (hg : Function.Involutive g) (hm : ∀ i ∈ s, g i ∈ s) (hw : ∀ i, w (g i) = w i)
    (he : ∀ i ∈ s, g i = i → Even (w i)) : Even (∑ i ∈ s, w i) := by
  rw [even_iff_two_dvd,←ZMod.natCast_eq_zero_iff,Nat.cast_sum]
  apply Finset.sum_involution (fun i _ => g i)
  · intro i _
    rw [hw,←two_mul,show (2 : ZMod 2) = 0 by decide,zero_mul]
  · intro i hi hne hfix
    exact hne ((ZMod.natCast_eq_zero_iff _ _).mpr (even_iff_two_dvd.mp (he i hi hfix)))
  · exact hm
  · exact fun i _ => hg i

theorem involution_even_residue {k E : Type*} [Field k] [Field E] [Algebra k E]
    [FiniteDimensional k E] (σ : E ≃ₐ[k] E) (h : Function.Involutive σ)
    (hne : σ ≠ 1) : Even (Module.finrank k E) := by
  have h2 : σ^2 = 1 := by
    rw [sq]
    exact AlgEquiv.ext h
  have ho : orderOf σ = 2 := orderOf_eq_prime h2 hne
  rw [← Module.finrank_mul_finrank k (IntermediateField.fixedField (Subgroup.zpowers σ)) E,
    IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers, ho]
  exact even_two.mul_left _

theorem odd_exp_and_residue_neg_one {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
    (G : R ≃+* R) (hi : Function.Involutive G)
    (hr : ∀ x, IsLocalRing.residue R (G x) = IsLocalRing.residue R x)
    (hc : (-1 : IsLocalRing.ResidueField R) ≠ 1) {π t : R} {u w : Rˣ} {e : ℕ}
    (hπ : π ≠ 0) (hu : G π = (u : R)*π)
    (ht : t = (w : R)*π^e) (hgt : G t = -t) :
    Odd e ∧ IsLocalRing.residue R u = -1 := by
  let ρ := IsLocalRing.residue R
  have h1 : G u * (u : R) = 1 := by
    apply mul_right_cancel₀ hπ
    rw [mul_assoc,←hu,←map_mul,←hu,hi π,one_mul]
  have h2 := congrArg ρ h1
  change ρ (G u * (u : R)) = ρ 1 at h2
  rw [map_mul,map_one,show ρ (G u) = ρ u from hr _,←sq] at h2
  have hw : G w * (u : R)^e = -(w : R) := by
    apply mul_right_cancel₀ (pow_ne_zero e hπ)
    rw [mul_assoc,←mul_pow,←hu,←map_pow,←map_mul,neg_mul,←ht,hgt]
  have hw' := congrArg ρ hw
  have hn : ρ w ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr w.isUnit
  have hpow : (ρ u)^e = -1 := by
    apply mul_left_cancel₀ hn
    rw [map_mul,map_pow,show ρ (G w) = ρ w from hr _,map_neg] at hw'
    rw [hw',mul_neg_one]
  have hz : ρ u = -1 := (sq_eq_one_iff.mp h2).resolve_left fun h =>
    hc (by rw [←hpow,h,one_pow])
  refine ⟨?_,hz⟩
  by_contra hn'
  have hev := Nat.not_odd_iff_even.mp hn'
  rw [hz,hev.neg_one_pow] at hpow
  exact hc hpow.symm

#print axioms normalization_mass
#print axioms even_weight_sum
#print axioms involution_even_residue
#print axioms odd_exp_and_residue_neg_one
end
end MultiplicationBudget.BReflection
