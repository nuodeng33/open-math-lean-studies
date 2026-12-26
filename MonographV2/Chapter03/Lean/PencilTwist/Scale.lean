module
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Clearing a finite tuple in the original discrete valuation ring.
All exponents are ordinary integers in the original field. -/
@[expose] public section
namespace MultiplicationBudget.PencilTwist
noncomputable section
set_option maxHeartbeats 1400000
variable (T : Type) [CommRing T] [IsDomain T] [IsDiscreteValuationRing T]
variable {E : Type} [Field E] [Algebra T E] [IsFractionRing T E]
local notation "ι" => algebraMap T E
local notation "ρ" => IsLocalRing.residue T

structure OddPole (z : E) where
  π : T
  prime : Irreducible π
  e : ℕ
  odd : Odd e
  u : Tˣ
  pole : z * (ι π)^e = ι u

theorem primitive_pair (x y : E) (hne : x ≠ 0 ∨ y ≠ 0) :
    ∃ s : E, s ≠ 0 ∧ ∃ a b : T, x = s * ι a ∧ y = s * ι b ∧ (ρ a ≠ 0 ∨ ρ b ≠ 0) := by
  by_cases hy : y = 0
  · exact ⟨x,hne.resolve_right (not_not.mpr hy),1,0,by simp,by simp [hy],Or.inl (by simp)⟩
  have hval : IsDiscreteValuationRing T ↔ ValuationRing T :=
    (IsDiscreteValuationRing.TFAE T
      (IsLocalRing.isField_iff_maximalIdeal_eq.not.mpr (IsDiscreteValuationRing.not_a_field T))).out 1 2
  let : ValuationRing T := hval.mp inferInstance
  obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective (A:=T) (x/y)
  have hb' : ι b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective T E)).mpr (mem_nonZeroDivisors_iff_ne_zero.mp hb)
  have eq : ι a * y = x * ι b := (div_eq_div_iff hb' hy).mp he
  rcases ValuationRing.dvd_total b a with ⟨c,hc⟩ | ⟨c,hc⟩
  · refine ⟨y,hy,c,1,?_,by simp,Or.inr (by simp)⟩
    rw [hc,map_mul] at eq
    apply mul_right_cancel₀ hb'
    exact eq.symm.trans (by ring)
  · rw [hc,map_mul] at eq hb'
    have ha := left_ne_zero_of_mul hb'
    have hy' : y = x * ι c := by
      apply mul_left_cancel₀ ha
      exact eq.trans (by ring)
    have hx : x ≠ 0 := by
      intro hz
      rw [hz,zero_mul] at hy'
      exact hy hy'
    exact ⟨x,hx,1,c,by simp,hy',Or.inl (by simp)⟩

theorem integral_tuple {I : Type*} [Finite I] (π : T) (hp : Irreducible π) (x : I → E) :
    ∃ n : ℕ, ∃ a : I → T, (∀ j, ι (a j) = x j * (ι π)^n) ∧
      (n = 0 ∨ ∃ j, ρ (a j) ≠ 0) := by
  classical
  have ex : ∃ n : ℕ, ∃ a : I → T, ∀ j, ι (a j) = x j * (ι π)^n := by
    obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors T) x
    obtain ⟨n,u,he⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
      (mem_nonZeroDivisors_iff_ne_zero.mp d.property) hp
    choose a ha using hd
    refine ⟨n,fun j => (↑u⁻¹ : T) * a j,?_⟩
    intro j
    have h : ι (a j) = (d.val : T) • x j := ha j
    rw [map_mul,h,Algebra.smul_def,he,map_mul,map_pow,←mul_assoc,←mul_assoc,
      ←map_mul,Units.inv_mul,map_one,one_mul,mul_comm]
  let n := Nat.find ex
  obtain ⟨a,ha⟩ := Nat.find_spec ex
  refine ⟨n,a,ha,?_⟩
  by_contra! h
  have hdiv (j : I) : π ∣ a j := by
    rw [← Ideal.mem_span_singleton, ← (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hp]
    exact (IsLocalRing.residue_eq_zero_iff _).mp (h.2 j)
  choose b hb using hdiv
  have hs : ∀ j, ι (b j) = x j * (ι π)^(n-1) := by
    intro j
    apply mul_right_cancel₀ ((map_ne_zero_iff _ (IsFractionRing.injective T E)).mpr hp.ne_zero)
    rw [mul_assoc,←pow_succ,show n-1+1=n by omega,←ha j,hb,map_mul,mul_comm]
  have hmin : n ≤ n-1 := Nat.find_min' ex ⟨b,hs⟩
  omega

variable {T}

theorem odd_pole_ne_even {z : E} (p : OddPole T z) (n : ℕ) (k w : T)
    (hk : ρ k ≠ 0) (hw : n = 0 ∨ ρ w ≠ 0)
    (he : z * (ι p.π)^(2*n) * ι k = ι w) : False := by
  have hp : ρ p.π = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr p.prime.not_isUnit
  have hu : ρ p.u ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr p.u.isUnit
  obtain ⟨m,hm⟩ := p.odd
  by_cases h : 2*n < p.e
  · have h₁ : (p.u : T)*k = w*p.π^(p.e-2*n) := by
      apply IsFractionRing.injective T E
      rw [map_mul,map_mul,map_pow,←p.pole,←he]
      conv_lhs => rw [show p.e = 2*n + (p.e-2*n) by omega,pow_add]
      ring
    apply mul_ne_zero hu hk
    rw [←map_mul,h₁,map_mul,map_pow,hp,zero_pow (by omega : p.e-2*n ≠ 0),mul_zero]
  · have h₁ : w = (p.u : T)*p.π^(2*n-p.e)*k := by
      apply IsFractionRing.injective T E
      rw [map_mul,map_mul,map_pow,←p.pole,←he]
      conv_lhs => rw [show 2*n = p.e + (2*n-p.e) by omega,pow_add]
      ring
    apply hw.resolve_left (by omega)
    rw [h₁,map_mul,map_mul,map_pow,hp,zero_pow (by omega : 2*n-p.e ≠ 0),mul_zero,zero_mul]

#print axioms primitive_pair
#print axioms integral_tuple
#print axioms odd_pole_ne_even
end
end MultiplicationBudget.PencilTwist
