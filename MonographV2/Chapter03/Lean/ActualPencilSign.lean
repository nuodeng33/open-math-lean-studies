import SemilinearMass
import StagesB.Scale
import Mathlib.RingTheory.Polynomial.Ideal
open Polynomial
namespace MultiplicationBudget.BReflection.Semilinear
open MultiplicationBudget.StagesB
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

def polynomialSign (R:Type) [CommRing R] : R[X]≃+*R[X] :=
  { compRingHom (-X) with
    invFun:=fun p=>p.comp (-X)
    left_inv:=comp_neg_X_comp_neg_X
    right_inv:=comp_neg_X_comp_neg_X }

lemma polynomialSign_apply {R:Type} [CommRing R] (p:R[X]) :
    polynomialSign R p=p.comp (-X) := rfl
lemma polynomialSign_involutive (R:Type) [CommRing R] : Function.Involutive (polynomialSign R) :=
  comp_neg_X_comp_neg_X
@[simp] lemma polynomialSign_X (R:Type) [CommRing R] : polynomialSign R X=-X := X_comp
@[simp] lemma polynomialSign_C {R:Type} [CommRing R] (r:R) : polynomialSign R (C r)=C r := C_comp

def zeroPrime (R:Type) [CommRing R] : Ideal R[X] := Ideal.span {(X:R[X])}
instance (R:Type) [Field R] : (zeroPrime R).IsMaximal := by
  rw [zeroPrime,←Polynomial.ker_constantCoeff]
  exact RingHom.ker_isMaximal_of_surjective (constantCoeff : R[X]→+*R) (fun r=>⟨C r,by simp⟩)
lemma zeroPrime_ne_bot (R:Type) [Field R] : zeroPrime R≠⊥ := by
  intro h
  have hm : (X:R[X])∈zeroPrime R := Ideal.subset_span (Set.mem_singleton _)
  rw [h,Ideal.mem_bot] at hm
  exact X_ne_zero hm

theorem polynomialSign_baseResidueFixed (R:Type) [CommRing R] :
    BaseResidueFixed (polynomialSign R) (zeroPrime R) := by
  intro p
  apply Ideal.Quotient.eq.mpr
  change (p.comp (-X)-p)∈Ideal.span {(X:R[X])}
  rw [Ideal.mem_span_singleton,X_dvd_iff,coeff_sub,coeff_zero_eq_eval_zero,coeff_zero_eq_eval_zero,eval_comp]
  simp

lemma even_support_fixed {R:Type} [CommRing R] (p:R[X])
    (h:∀ n:ℕ,n%2=1→p.coeff n=0) : polynomialSign R p=p := by
  rw [polynomialSign_apply,comp_eq_sum_left]
  conv_rhs => rw [←sum_C_mul_X_pow_eq p]
  unfold Polynomial.sum
  apply Finset.sum_congr rfl
  intro n hn
  have he : Even n := Nat.even_iff.2 (by
    have hn0:=mem_support_iff.mp hn
    by_contra hne
    exact hn0 (h n (by omega)))
  change C (p.coeff n)*(-X)^n=C (p.coeff n)*X^n
  rw [he.neg_pow]

lemma family₁_even_coeff {R:Type} [CommRing R] (x:Fin 31→R) (j:Fin 31)
    (n:ℕ) (hn:n%2=1) : (family₁ x j).coeff n=0 := by
  unfold family₁ strip
  split
  · next h => exact raw_coeff_zero x j n (by unfold dst₁ at h;omega)
  · next h =>
    rw [coeff_divX]
    exact raw_coeff_zero x j (n+1) (by unfold dst₁ at h;omega)
lemma family₂_even_coeff {R:Type} [CommRing R] (x:Fin 31→R) (j:Fin 31)
    (n:ℕ) (hn:n%2=1) : (family₂ x j).coeff n=0 := by
  unfold family₂ strip
  split
  · next h => exact quarter_support (support x j) n (by unfold dst₂ at h;omega)
  · next h =>
    rw [coeff_divX]
    exact quarter_support (support x j) (n+1) (by unfold dst₂ at h;omega)

/-- Both exact normalized original pencils are invariant under t↦-t,
while their original odd source coordinates are subsequently t-scaled. -/
theorem family₁_sign_fixed {R:Type} [CommRing R] (x:Fin 31→R) (j:Fin 31) :
    polynomialSign R (family₁ x j)=family₁ x j :=
  even_support_fixed _ (fun n=>family₁_even_coeff x j n)
theorem family₂_sign_fixed {R:Type} [CommRing R] (x:Fin 31→R) (j:Fin 31) :
    polynomialSign R (family₂ x j)=family₂ x j :=
  even_support_fixed _ (fun n=>family₂_even_coeff x j n)

def fractionSign (R:Type) [CommRing R] [IsDomain R] :
    FractionRing R[X]≃+*FractionRing R[X] :=
  IsFractionRing.ringEquivOfRingEquiv (polynomialSign R)
lemma fractionSign_poly {R:Type} [CommRing R] [IsDomain R] (p:R[X]) :
    fractionSign R (algebraMap R[X] (FractionRing R[X]) p)=
      algebraMap R[X] (FractionRing R[X]) (polynomialSign R p) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _

lemma fractionSign_involutive (R:Type) [CommRing R] [IsDomain R] :
    Function.Involutive (fractionSign R) := by
  have h : (fractionSign R).toRingHom.comp (fractionSign R).toRingHom=RingHom.id _ := by
    apply IsFractionRing.ringHom_ext (A:=R[X])
    intro p
    change fractionSign R (fractionSign R (algebraMap R[X] (FractionRing R[X]) p))=_
    rw [fractionSign_poly,fractionSign_poly,polynomialSign_involutive]
    rfl
  exact fun x=>DFunLike.congr_fun h x

theorem family₁_fraction_fixed {R:Type} [CommRing R] [IsDomain R] (x:Fin 31→R) (j:Fin 31) :
    fractionSign R (algebraMap R[X] (FractionRing R[X]) (family₁ x j)) =
      algebraMap R[X] (FractionRing R[X]) (family₁ x j) := by
  rw [fractionSign_poly,family₁_sign_fixed]
theorem family₂_fraction_fixed {R:Type} [CommRing R] [IsDomain R] (x:Fin 31→R) (j:Fin 31) :
    fractionSign R (algebraMap R[X] (FractionRing R[X]) (family₂ x j)) =
      algebraMap R[X] (FractionRing R[X]) (family₂ x j) := by
  rw [fractionSign_poly,family₂_sign_fixed]

#print axioms polynomialSign_baseResidueFixed
#print axioms family₁_fraction_fixed
#print axioms family₂_fraction_fixed
end
end MultiplicationBudget.BReflection.Semilinear
