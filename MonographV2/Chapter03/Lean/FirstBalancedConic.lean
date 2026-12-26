import PencilTwist.Parameters
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.ZMod.Basic



namespace MF25.ReflectionBalancedConic

/-- The identity follows by multiplying the substituted equation by -2. -/
theorem completed_square {K : Type*} [CommRing K] (h d x : K)
    (hh : h = 5 - 6*d - 3*x)
    (he : 10*h*d + 5*h*x - 45*h + 30*d^2 + 30*d*x - 50*d + 5*x^2 - 25*x - 3 = 0) :
    5 * (3 * (2*d + x - 9)^2 + x^2) = 759 := by
  rw [hh] at he
  linear_combination -2 * he

/-- First reduce the original equation, then cancel one factor of five
and reduce again. -/
theorem divisible (P Q R : ℤ) (he : 5 * (3 * P^2 + Q^2) = 759 * R^2) :
    (5 : ℤ) ∣ P ∧ (5 : ℤ) ∣ Q ∧ (5 : ℤ) ∣ R := by
  have first : ∀ r : ZMod 5, 0 = 759 * r^2 → r = 0 := by decide
  have hr : (5 : ℤ) ∣ R := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd R 5).mp
    apply first
    have h := congrArg (fun t : ℤ => (t : ZMod 5)) he
    push_cast at h
    rw [show (5 : ZMod 5) = 0 by decide, zero_mul] at h
    exact h
  obtain ⟨r, hR⟩ := hr
  rw [hR] at he
  have hred : 3 * P^2 + Q^2 = 5 * (759 * r^2) := by
    apply mul_left_cancel₀ (by decide : (5 : ℤ) ≠ 0)
    linear_combination he
  have second : ∀ p q : ZMod 5, 3 * p^2 + q^2 = 0 → p = 0 ∧ q = 0 := by decide
  have hpq := second P Q (by
    have h := congrArg (fun t : ℤ => (t : ZMod 5)) hred
    push_cast at h
    rw [show (5 : ZMod 5) = 0 by decide, zero_mul] at h
    exact h)
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd P 5).mp hpq.1,
    (ZMod.intCast_zmod_eq_zero_iff_dvd Q 5).mp hpq.2, ⟨r, hR⟩⟩

theorem no_primitive_solution :
    ¬ ∃ P Q R : ℤ, 5 * (3 * P^2 + Q^2) = 759 * R^2 ∧
      ¬ ((5 : ℤ) ∣ P ∧ (5 : ℤ) ∣ Q ∧ (5 : ℤ) ∣ R) := by
  rintro ⟨P, Q, R, he, hn⟩
  exact hn (divisible P Q R he)

#print axioms completed_square
#print axioms divisible
#print axioms no_primitive_solution

end MF25.ReflectionBalancedConic

/-! In the tied ninth and tenth regimes the residual equation becomes a
binary norm of discriminant −3. Descend the homogenizing coordinate by
five over the integers and then take field norms over the original label
field. The label field may have arbitrary transcendence degree. -/
namespace MultiplicationBudget.BReflection.Balanced
open MF25.ReflectionBalancedConic PencilTwist
noncomputable section
set_option maxHeartbeats 1650000
set_option maxRecDepth 17000

def Obstruction (K : Type*) [CommRing K] :=
  ∀ P Q R : K, 5*(3*P^2+Q^2)=759*R^2 → R=0

theorem integral : Obstruction ℤ := by
  intro P Q R h
  generalize hn : R.natAbs=n
  induction n using Nat.strong_induction_on generalizing P Q R with
  | ind n ih =>
    by_cases hz : n=0
    · omega
    obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩⟩ := divisible P Q R h
    have red : 5*(3*a^2+b^2)=759*c^2 := by
      apply mul_left_cancel₀ (by decide : (25:ℤ)≠0)
      linear_combination h
    have hlt : c.natAbs<n := by omega
    rw [ih _ hlt a b c red rfl,mul_zero]

theorem fractions (A K : Type*) [CommRing A] [IsDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K] (obs : Obstruction A) :
    Obstruction K := by
  intro P Q R h
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors A) (![P,Q,R] : Fin 3 → K)
  let t := algebraMap A K d.val
  have hn : t ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr (mem_nonZeroDivisors_iff_ne_zero.mp d.property)
  obtain ⟨a,ha⟩ := hd 0
  obtain ⟨b,hb⟩ := hd 1
  obtain ⟨c,hc⟩ := hd 2
  rw [Algebra.smul_def] at ha hb hc
  change algebraMap A K a=t*P at ha
  change algebraMap A K b=t*Q at hb
  change algebraMap A K c=t*R at hc
  have eq : 5*(3*a^2+b^2)=759*c^2 := by
    apply IsFractionRing.injective A K
    simp only [map_mul,map_ofNat,map_add,map_pow,ha,hb,hc]
    linear_combination t^2*h
  rw [obs a b c eq,map_zero] at hc
  exact (mul_eq_zero.mp hc.symm).resolve_left hn

theorem rational : Obstruction ℚ := fractions ℤ ℚ integral

theorem parameters (ι : Type*) : Obstruction (FractionRing (MvPolynomial ι ℚ)) := by
  apply fractions (MvPolynomial ι ℚ)
  intro P Q R h
  apply MvPolynomial.funext
  intro x
  rw [map_zero]
  apply rational (MvPolynomial.eval x P) (MvPolynomial.eval x Q)
  simpa only [map_mul,map_add,map_ofNat,map_pow] using congrArg (MvPolynomial.eval x) h

theorem odd_degree {K E : Type*} [Field K] [CharZero K] [Field E] [Algebra K E]
    (obs : Obstruction K) (ho : Odd (Module.finrank K E)) :
    ∀ P Q : E, 5*(3*P^2+Q^2)≠759 := by
  let : FiniteDimensional K E := .of_finrank_pos ho.pos
  intro P Q h
  obtain ⟨r,s,hn⟩ := norm_pair E (-3:K) Q P
  rw [Algebra.smul_def,map_neg,map_ofNat] at hn
  have he : 5*(Q^2 - (-3:E)*P^2)=759 := by linear_combination h
  have h5 : Algebra.norm K (5:E) = 5 ^ Module.finrank K E := by
    simpa only [map_ofNat] using Algebra.norm_algebraMap (S:=E) (5:K)
  have h759 : Algebra.norm K (759:E) = 759 ^ Module.finrank K E := by
    simpa only [map_ofNat] using Algebra.norm_algebraMap (S:=E) (759:K)
  obtain ⟨m,hm⟩ := ho
  rw [mul_comm 2 m] at hm
  have e := congrArg (Algebra.norm K) he
  rw [map_mul,h5,hn,h759,hm,pow_succ (5:K) (m*2),pow_mul,pow_succ (759:K) (m*2),pow_mul] at e
  have hz := obs (5^m*s) (5^m*r) (759^m) (by
    calc
      _ = (5^m)^2*5*(r^2-(-3)*s^2) := by ring
      _ = (759^m)^2*759 := e
      _ = _ := by ring)
  exact pow_ne_zero m (by norm_num : (759:K)≠0) hz

theorem labels {ι E : Type*} [Field E] [Algebra ℚ E]
    (y : ι → E) (hy : AlgebraicIndependent ℚ y)
    (ho : Odd (Module.finrank ↥(IntermediateField.adjoin ℚ (Set.range y)) E))
    (h d x : E) (hh : h=5-6*d-3*x)
    (he : 10*h*d+5*h*x-45*h+30*d^2+30*d*x-50*d+5*x^2-25*x-3=0) : False := by
  let K := ↥(IntermediateField.adjoin ℚ (Set.range y))
  have obs : Obstruction K := by
    let φ := hy.reprField.toRingHom
    intro P Q R h0
    apply (map_eq_zero_iff φ φ.injective).mp
    apply parameters ι (φ P) (φ Q)
    simpa only [map_mul,map_add,map_ofNat,map_pow] using congrArg φ h0
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  exact odd_degree obs ho _ _ (completed_square h d x hh he)

#print axioms integral
#print axioms rational
#print axioms parameters
#print axioms odd_degree
#print axioms labels
end
end MultiplicationBudget.BReflection.Balanced
