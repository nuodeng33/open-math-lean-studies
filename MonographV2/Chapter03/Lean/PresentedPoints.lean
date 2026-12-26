import BRawNaturalFiber
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Length
open MvPolynomial
namespace MultiplicationBudget.PresentedPoints
noncomputable section
variable {A : Type} [CommRing A]
variable {σ τ : Type}
set_option maxHeartbeats 800000
set_option maxRecDepth 10000

def relIdeal (e:τ→MvPolynomial σ A) : Ideal (MvPolynomial σ A) :=
  Ideal.span (Set.range e)
abbrev Coord (e:τ→MvPolynomial σ A) := MvPolynomial σ A ⧸ relIdeal e

def gen (e:τ→MvPolynomial σ A) (i:σ) : Coord e :=
  Ideal.Quotient.mk (relIdeal e) (X i)

variable {R:Type} [CommRing R] [Algebra A R]

abbrev Point (e:τ→MvPolynomial σ A) (R:Type) [CommRing R] [Algebra A R] :=
  {v:σ→R // ∀ j, MvPolynomial.aeval v (e j)=0}

def evaluate (e:τ→MvPolynomial σ A) (v:Point e R) : Coord e →ₐ[A] R :=
  Ideal.Quotient.liftₐ (relIdeal e) (MvPolynomial.aeval v.val) (by
    intro p hp
    have h : relIdeal e ≤ RingHom.ker (MvPolynomial.aeval v.val).toRingHom := by
      apply Ideal.span_le.mpr
      rintro q ⟨j,rfl⟩
      exact v.property j
    exact h hp)

@[simp] theorem evaluate_gen (e:τ→MvPolynomial σ A) (v:Point e R) (i:σ) :
    evaluate e v (gen e i)=v.val i := by
  change MvPolynomial.aeval v.val (X i)=v.val i
  exact MvPolynomial.aeval_X _ _

theorem hom_ext {e:τ→MvPolynomial σ A} {f g:Coord e→ₐ[A] R}
    (h:∀ i, f (gen e i)=g (gen e i)) : f=g := by
  have he : f.comp (Ideal.Quotient.mkₐ A (relIdeal e))=g.comp (Ideal.Quotient.mkₐ A (relIdeal e)) := by
    ext i
    exact h i
  ext x
  obtain ⟨y,rfl⟩:=Ideal.Quotient.mkₐ_surjective A (relIdeal e) x
  exact DFunLike.congr_fun he y

def universal (e:τ→MvPolynomial σ A) : Point e (Coord e) :=
  ⟨gen e,by
    intro j
    have he : MvPolynomial.aeval (gen e)=Ideal.Quotient.mkₐ A (relIdeal e) := by
      ext i
      simp [gen]
    rw [he]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self j))⟩

def mapPoint {S:Type} [CommRing S] [Algebra A S] (f:R→ₐ[A] S)
    (e:τ→MvPolynomial σ A) (v:Point e R) : Point e S :=
  ⟨f ∘ v.val,by
    intro j
    have h : MvPolynomial.aeval (f ∘ v.val)=f.comp (MvPolynomial.aeval v.val) := by
      ext i
      simp [Function.comp_apply]
    rw [h,AlgHom.comp_apply,v.property,map_zero]⟩

/-- Every point of a presented affine scheme over an A-algebra determines
one and only one A-algebra morphism out of its actual coordinate algebra. -/
def pointEquiv (e:τ→MvPolynomial σ A) : (Coord e→ₐ[A] R) ≃ Point e R where
  toFun f:=mapPoint f e (universal e)
  invFun v:=evaluate e v
  left_inv f:=hom_ext (fun i=>by simp [mapPoint,universal,Function.comp_apply])
  right_inv v:=Subtype.ext (funext fun i=>by simp [mapPoint,universal,Function.comp_apply])

theorem nontrivial_of_point [Nontrivial R] {e:τ→MvPolynomial σ A} (v:Point e R) :
    Nontrivial (Coord e) := by
  refine ⟨⟨0,1,?_⟩⟩
  intro h
  have hh:=congrArg (evaluate e v) h
  rw [map_zero,map_one] at hh
  exact zero_ne_one hh

#print axioms pointEquiv
#print axioms nontrivial_of_point
end
end MultiplicationBudget.PresentedPoints
