module

public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import MatrixCertificates.DegreeSixAlgebraic
public import Mathlib.Algebra.Algebra.Pi

@[expose] public section

namespace MultiplicationBudget.ReverseBounds
open Polynomial
noncomputable section


variable {ι J : Type} {A B : Type} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]

lemma map_aeval (f : A →+* B) (v : J → A) (p : MvPolynomial J ℚ) :
    f (MvPolynomial.aeval v p) = MvPolynomial.aeval (f ∘ v) p := by
  let g : A →ₐ[ℚ] B := { f with commutes' := f.map_rat_algebraMap }
  have e : g.comp (MvPolynomial.aeval v : MvPolynomial J ℚ →ₐ[ℚ] A) =
      MvPolynomial.aeval (f ∘ v) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,MvPolynomial.aeval_X,MvPolynomial.aeval_X]
    rfl
  exact DFunLike.congr_fun e p

/-- On a family with no rational identity the coordinate functions are independent. -/
lemma independent_functions (v : ι → J → ℝ)
    (h : ∀ p : MvPolynomial J ℚ, (∀ i, MvPolynomial.aeval (v i) p = 0) → p = 0) :
    AlgebraicIndependent ℚ (fun j i => v i j) := by
  apply algebraicIndependent_iff.mpr
  intro p hp
  apply h p
  intro i
  have he := map_aeval (Pi.evalRingHom (fun _ : ι => ℝ) i) (fun j i => v i j) p
  rw [hp,map_zero] at he
  exact he.symm

lemma char_zero_of_rat (K : Type) [Field K] [Algebra ℚ K] : CharZero K := by
  refine ⟨fun a b h => ?_⟩
  have e : (a:ℚ) = (b:ℚ) := by
    apply (algebraMap ℚ K).injective
    rwa [map_natCast,map_natCast]
  exact_mod_cast e

/-- A prime disjoint from the nonzero polynomial evaluations gives a single
field point. This also works for nonconstructible families of output vectors. -/
theorem independent_field {x : J → A} (h : AlgebraicIndependent ℚ x) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (φ : A →+* K),
      AlgebraicIndependent ℚ (φ ∘ x) := by
  let S := (nonZeroDivisors (MvPolynomial J ℚ)).map (MvPolynomial.aeval x)
  have dis : Disjoint (↑(⊥ : Ideal A) : Set A) (↑S : Set A) := by
    apply Set.disjoint_left.mpr
    intro u hu hs
    obtain ⟨p,hp,rfl⟩ := Submonoid.mem_map.mp hs
    exact (mem_nonZeroDivisors_iff_ne_zero.mp hp)
      (algebraicIndependent_iff.mp h p (Ideal.mem_bot.mp hu))
  obtain ⟨I,hI,_,hS⟩ := Ideal.exists_le_prime_disjoint ⊥ S dis
  let K := FractionRing (A ⧸ I)
  let φ := (algebraMap (A ⧸ I) K).comp (Ideal.Quotient.mk I)
  let : CharZero K := char_zero_of_rat K
  refine ⟨K,inferInstance,inferInstance,φ,algebraicIndependent_iff.mpr ?_⟩
  intro p hp
  by_contra ne
  rw [← map_aeval] at hp
  have hz : Ideal.Quotient.mk I (MvPolynomial.aeval x p) = 0 := by
    apply IsFractionRing.injective (A ⧸ I) K
    rw [map_zero]
    exact hp
  exact Set.disjoint_left.mp hS (Ideal.Quotient.eq_zero_iff_mem.mp hz)
    (Submonoid.mem_map.mpr ⟨p,mem_nonZeroDivisors_iff_ne_zero.mpr ne,rfl⟩)

end
end MultiplicationBudget.ReverseBounds
