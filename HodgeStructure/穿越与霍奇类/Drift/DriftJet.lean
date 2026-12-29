import DriftRecover
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.LocalRing.RingHom.Basic
noncomputable section
namespace MovingPole
open PowerSeries IsLocalRing
variable {K : Type*} [Field K] {n k : ℕ}
abbrev J (K : Type*) [Field K] (n : ℕ) :=
  K⟦X⟧ ⧸ (Ideal.span {X^(n+1)} : Ideal K⟦X⟧)

theorem nilComplete {A : Type*} [CommRing A] (I : Ideal A) (h : I^n = ⊥) :
    IsAdicComplete I A where
  haus' x hx := by
    specialize hx n
    rw [h,Submodule.bot_smul,SModEq.bot] at hx
    exact hx
  prec' f hf := by
    refine ⟨f n,?_⟩
    intro i
    rcases le_total i n with hi | hi
    · exact hf hi
    · have he := hf hi
      rw [h,Submodule.bot_smul,SModEq.bot] at he
      rw [he]

theorem jetLocal (K : Type*) [Field K] (n : ℕ) : IsLocalRing (J K n) := by
  have : Nontrivial (J K n) := by
    apply Ideal.Quotient.nontrivial_iff.mpr
    rw [Ne,Ideal.span_singleton_eq_top]
    intro h
    rw [pow_succ'] at h
    exact prime_X.not_isUnit (isUnit_of_mul_isUnit_left h)
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective

attribute [local instance] jetLocal

theorem jetComplete (K : Type*) [Field K] (n : ℕ) :
    IsAdicComplete (maximalIdeal (J K n)) (J K n) := by
  apply nilComplete (n := n+1)
  rw [← map_maximalIdeal_of_surjective
    (Ideal.Quotient.mk (Ideal.span {X^(n+1)} : Ideal K⟦X⟧)) Ideal.Quotient.mk_surjective,
    maximalIdeal_eq_span_X,← Ideal.map_pow,Ideal.span_singleton_pow,Ideal.map_quotient_self]

end MovingPole
