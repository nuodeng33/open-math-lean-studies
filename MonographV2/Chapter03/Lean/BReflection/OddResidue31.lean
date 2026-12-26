module
public import BGeneralQuarter.OddPlace
public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.RingTheory.Ideal.Int
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic
@[expose] public section
namespace MultiplicationBudget.BReflection
noncomputable section

theorem square_descends_odd_extension (K L : Type*) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    (ho : Odd (Module.finrank K L)) (a : K) (h : IsSquare (algebraMap K L a)) : IsSquare a := by
  by_cases ha : a=0
  · subst a; exact ⟨0,by simp⟩
  obtain ⟨b,hb⟩ := h
  obtain ⟨n,hn⟩ := ho
  have hn' : Module.finrank K L=n+n+1 := by omega
  have hh : a^(n+n+1)=Algebra.norm K b * Algebra.norm K b := by
    simpa only [Algebra.norm_algebraMap, map_mul, hn'] using congrArg (Algebra.norm K) hb
  refine ⟨Algebra.norm K b / a^n,?_⟩
  calc
    a=a^(n+n+1)/(a^n*a^n) := by
      rw [pow_add,pow_one,pow_add]
      field_simp [ha]
    _=(Algebra.norm K b / a^n)*(Algebra.norm K b / a^n) := by rw [hh,div_mul_div_comm]

theorem nonsquare_odd_extension (K L : Type*) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    (ho : Odd (Module.finrank K L)) {a : K} (ha : ¬IsSquare a) : ¬IsSquare (algebraMap K L a) :=
  fun h=>ha (square_descends_odd_extension K L ho a h)

instance prime31Fact : Fact (Nat.Prime 31) := ⟨by decide⟩

theorem mod31_nonsquare_euler {a : ZMod 31} (h : a^15 = -1) : ¬IsSquare a := by
  rintro ⟨b,hb⟩
  have hn : b≠0 := by
    intro he
    rw [he,mul_zero] at hb
    rw [hb] at h
    exact (by decide : ((0:ZMod 31)^15) ≠ -1) h
  have hp : b^30=1 := by simpa using ZMod.pow_card_sub_one_eq_one hn
  have he : (b*b)^15=b^30 := by ring
  rw [hb,he,hp] at h
  exact (by decide : (1:ZMod 31) ≠ -1) h

theorem mod31_three_nonsquare : ¬IsSquare (3 : ZMod 31) := mod31_nonsquare_euler (by decide)
theorem mod31_six_nonsquare : ¬IsSquare (6 : ZMod 31) := mod31_nonsquare_euler (by decide)
theorem mod31_neg231_nonsquare : ¬IsSquare (-231 : ZMod 31) := mod31_nonsquare_euler (by decide)

def prime31Ideal : Ideal ℤ := Ideal.span {(31:ℤ)}
instance prime31IdealMaximal : prime31Ideal.IsMaximal := by
  unfold prime31Ideal
  exact Int.ideal_span_isMaximal_of_prime 31

def prime31ResidueEquiv : ZMod 31 ≃+* prime31Ideal.ResidueField :=
  (Int.quotientSpanNatEquivZMod 31).symm.trans (RingEquiv.ofBijective
    (algebraMap (ℤ ⧸ prime31Ideal) prime31Ideal.ResidueField)
    (Ideal.bijective_algebraMap_quotient_residueField prime31Ideal))

theorem prime31_residue_nonsquare (z : ℤ) (h : ¬IsSquare (z : ZMod 31)) : ¬IsSquare (z : prime31Ideal.ResidueField) := by
  rintro ⟨b,hb⟩
  apply h
  exact ⟨prime31ResidueEquiv.symm b,by simpa only [map_intCast,map_mul] using congrArg prime31ResidueEquiv.symm hb⟩

theorem odd_inertia31_nonsquare {S : Type*} [CommRing S] [Algebra ℤ S] [Module.Finite ℤ S]
    (q : prime31Ideal.primesOver S) (ho : Odd (q.val.inertiaDeg ℤ)) (z : ℤ) (hz : ¬IsSquare (z : ZMod 31)) :
    ¬IsSquare (z : q.val.ResidueField) := by
  let := Localization.AtPrime.algebraOfLiesOver prime31Ideal q.val
  have hdeg : q.val.inertiaDeg ℤ = Module.finrank prime31Ideal.ResidueField q.val.ResidueField := Ideal.inertiaDeg_eq prime31Ideal q.val
  rw [hdeg] at ho
  have : FiniteDimensional prime31Ideal.ResidueField q.val.ResidueField :=
    FiniteDimensional.of_finrank_pos (by obtain ⟨k,hk⟩:=ho; omega)
  have h := nonsquare_odd_extension prime31Ideal.ResidueField q.val.ResidueField ho (prime31_residue_nonsquare z hz)
  simpa only [map_intCast] using h

theorem odd_numberfield_place31 (L : Type*) [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L]
    (ho : Odd (Module.finrank ℚ L)) :
    ∃ q : prime31Ideal.primesOver (integralClosure ℤ L),
      Odd (q.val.ramificationIdx ℤ) ∧ Odd (q.val.inertiaDeg ℤ) ∧
      ¬IsSquare (3 : q.val.ResidueField) ∧ ¬IsSquare (6 : q.val.ResidueField) ∧ ¬IsSquare (-231 : q.val.ResidueField) := by
  obtain ⟨q,he,hf⟩:=MF25.GeneralQuarter.odd_prime_of_odd_field_degree (R:=ℤ) (K:=ℚ) (L:=L) prime31Ideal ho
  let : Module.Finite ℤ (integralClosure ℤ L) := IsIntegralClosure.finite ℤ ℚ L _
  refine ⟨q,he,hf,?_,?_,?_⟩
  · simpa using odd_inertia31_nonsquare q hf 3 (by simpa using mod31_three_nonsquare)
  · simpa using odd_inertia31_nonsquare q hf 6 (by simpa using mod31_six_nonsquare)
  · simpa using odd_inertia31_nonsquare q hf (-231) (by simpa using mod31_neg231_nonsquare)
#print axioms square_descends_odd_extension
#print axioms odd_numberfield_place31
end
end MultiplicationBudget.BReflection
