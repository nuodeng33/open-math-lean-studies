module
public import BReflection.OddResidue31
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Algebra.Polynomial.FieldDivision
@[expose] public section
namespace MultiplicationBudget.BReflection
open Polynomial
open scoped nonZeroDivisors
noncomputable section

variable {A F : Type*} [CommRing A] [IsDomain A] [Field F] [Algebra A F] [IsFractionRing A F]

def spreadEmbed (d : A) (hd : d≠0) : Localization.Away d→+*F :=
  IsLocalization.Away.lift d (isUnit_iff_ne_zero.mpr (fun h=>hd ((IsFractionRing.injective A F) (h.trans (map_zero (algebraMap A F)).symm))))

omit [IsDomain A] in
@[simp] theorem spreadEmbed_algebraMap (d : A) (hd : d≠0) (a : A) : spreadEmbed (F:=F) d hd (algebraMap A (Localization.Away d) a)=algebraMap A F a := by
  unfold spreadEmbed; exact IsLocalization.Away.lift_eq _ _ _

omit [IsDomain A] in
theorem spreadEmbed_injective (d : A) (hd : d≠0) : Function.Injective (spreadEmbed (F:=F) d hd) := by
  apply IsLocalization.injective_of_map_algebraMap_zero (M:=Submonoid.powers d)
  intro a ha
  rw [spreadEmbed_algebraMap] at ha
  have h : a=0 := (IsFractionRing.injective A F) (ha.trans (map_zero (algebraMap A F)).symm)
  rw [h,map_zero]

theorem finite_polynomials_spread {ι : Type*} [Finite ι] (P : ι→F[X]) :
    ∃ d : A, ∃ hd : d≠0, ∃ Q : ι→(Localization.Away d)[X],
      ∀ i, (Q i).map (spreadEmbed (F:=F) d hd)=P i := by
  classical
  let I := Σ i : ι, Fin ((P i).natDegree+1)
  let f : I→F := fun t => (P t.1).coeff t.2.val
  obtain ⟨d,hD⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors A) f
  have hd : (d:A)≠0 := mem_nonZeroDivisors_iff_ne_zero.mp d.property
  have hD' : ∀ t : I, ∃ a : A, algebraMap A F a=(d:A) • f t := hD
  choose a ha using hD'
  let D := (d:A)
  let S := Localization.Away D
  let d' : Submonoid.powers D := ⟨D,⟨1,pow_one D⟩⟩
  let g : S→+*F := spreadEmbed D hd
  let liftCoeff : I→S := fun t=>IsLocalization.mk' S (a t) d'
  have hLift (t : I) : g (liftCoeff t)=f t := by
    have he := congrArg g (IsLocalization.mk'_spec S (a t) d')
    change g (liftCoeff t * algebraMap A S D)=g (algebraMap A S (a t)) at he
    have hg (z : A) : g (algebraMap A S z)=algebraMap A F z := spreadEmbed_algebraMap D hd z
    have ha' : algebraMap A F (a t)=algebraMap A F D * f t := by simpa only [Algebra.smul_def] using ha t
    rw [map_mul,hg,hg,ha'] at he
    exact (mul_right_cancel₀ (fun h=>hd ((IsFractionRing.injective A F) (h.trans (map_zero (algebraMap A F)).symm)))) (he.trans (mul_comm _ _))
  let Q : ι→S[X] := fun i=>(P i).sum (fun n _=>monomial n (if hn : n < (P i).natDegree+1 then liftCoeff ⟨i,⟨n,hn⟩⟩ else 0))
  refine ⟨D,hd,Q,?_⟩
  intro i
  change (∑ n ∈ (P i).support, monomial n (if hn : n < (P i).natDegree+1 then liftCoeff ⟨i,⟨n,hn⟩⟩ else 0)).map g = P i
  rw [Polynomial.map_sum]
  calc
    _ = ∑ n ∈ (P i).support, monomial n ((P i).coeff n) := by
      refine Finset.sum_congr rfl (fun n hn=>?_)
      have hlt : n < (P i).natDegree+1 := Nat.lt_succ_of_le (le_natDegree_of_ne_zero (mem_support_iff.mp hn))
      rw [dite_eq_left hlt,Polynomial.map_monomial,hLift]
    _ = P i := Polynomial.sum_monomial_eq (P i)
#print axioms finite_polynomials_spread
end
end MultiplicationBudget.BReflection
