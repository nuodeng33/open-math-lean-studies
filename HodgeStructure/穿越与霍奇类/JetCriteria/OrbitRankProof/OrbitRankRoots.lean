import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Basic

open Polynomial
namespace OrbitRank

variable {R S G ι : Type*} [CommRing R] [CommRing S] [Fintype ι]

def pos (ε : R →+* S) (ρ : G → R →+* R) (x : R) : Prop :=
  ε x = 0 ∧ ∀ g, ρ g x = x

noncomputable def cut (ε : R →+* S) (ρ : G → R →+* R) : Ideal R :=
  Ideal.span {x | pos ε ρ x}

noncomputable def residue (A : ι → R[X]) : (R[X])[X] :=
  (∏ i : ι, (X - C (A i))) - X ^ Fintype.card ι

theorem permuted (A : ι → R[X]) (ρ : R →+* R) (σ : Equiv.Perm ι)
    (h : ∀ i, (A i).map ρ = A (σ i)) :
    (residue A).map (mapRingHom ρ) = residue A := by
  have hh (i : ι) : mapRingHom ρ (A i) = A (σ i) := h i
  unfold residue
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
    Polynomial.map_prod, hh]
  rw [Equiv.prod_comp σ (fun i => X - C (A i))]

theorem augmented (A : ι → R[X]) (ε : R →+* S) (h : ∀ i, (A i).map ε = 0) :
    (residue A).map (mapRingHom ε) = 0 := by
  have hh (i : ι) : mapRingHom ε (A i) = 0 := h i
  unfold residue
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
    Polynomial.map_prod, hh, map_zero, sub_zero, Finset.prod_const,
    Finset.card_univ, sub_self]

theorem transport (A : ι → R[X]) (f : R →+* S) (k l : ℕ) :
    f (((residue A).coeff k).coeff l) =
      (((residue A).map (mapRingHom f)).coeff k).coeff l := by
  rw [coeff_map]
  exact (coeff_map f l).symm

theorem guarded (A : ι → R[X]) (ε : R →+* S) (ρ : G → R →+* R)
    (σ : G → Equiv.Perm ι) (hε : ∀ i, (A i).map ε = 0)
    (hρ : ∀ g i, (A i).map (ρ g) = A (σ g i)) (k l : ℕ) :
    pos ε ρ (((residue A).coeff k).coeff l) := by
  constructor
  · rw [transport, augmented A ε hε, coeff_zero, coeff_zero]
  · intro g
    rw [transport, permuted A (ρ g) (σ g) (hρ g)]

end OrbitRank
