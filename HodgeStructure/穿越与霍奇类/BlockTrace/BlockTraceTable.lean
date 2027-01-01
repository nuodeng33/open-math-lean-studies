import BlockTracePoly
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Polynomial.BigOperators

noncomputable section
namespace BlockTrace
open Polynomial
variable {K R : Type*} [Field K] [CommRing R] {w S : R} {b m k a : ℕ}

theorem det_degree {A : Type*} [CommRing A]
    (F : Matrix (Fin k) (Fin k) A[X])
    (h : ∀ i j, (F i j).natDegree ≤ m-1) :
    F.det.natDegree ≤ k*(m-1) := by
  rw [Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro g _
  refine le_trans ?_ ((natDegree_prod_le Finset.univ
    (fun i => F (g i) i)).trans ?_)
  · rcases Int.units_eq_one_or (Equiv.Perm.sign g) with e|e
    · rw [e,one_smul]
    · rw [e,Units.neg_smul,one_smul,natDegree_neg]
  · simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using
      Finset.sum_le_sum (s:=Finset.univ)
        (fun i _ => h (g i) i)

def point (f : K →+* R) (a b : ℕ) (w S : R) :=
  two f (power a b w S) (power a b w S ^ a - w^(a*b))

def agrees (w x y : R) := (x=0 ∧ y=0) ∨ ∃ i, At w i x ∧ At w i y

theorem minor_agrees (hw : Small w) (hs : IsUnit S) (ha : 2 ≤ a)
    (hu : IsUnit (a:R)) (f : K →+* R) (F : Matrix (Fin k) (Fin k) K[X][X])
    (h : ∀ i j, (F i j).natDegree ≤ m-1) {d : ℕ} (ht : d*(m-1)<b) (hk : k≤d) :
    agrees w (F.map (point f a b w S)).det (F.map (point f a b w 1)).det := by
  change agrees w ((point f a b w S).mapMatrix F).det ((point f a b w 1).mapMatrix F).det
  rw [← RingHom.map_det,← RingHom.map_det]
  by_cases he : F.det = 0
  · exact Or.inl (by simp [he])
  · exact Or.inr (joint hw (power_at hw a b) (delta_at hw hs ha hu b)
      (power_at hw a b) (delta_at hw isUnit_one ha hu b) f he (enough ht hk (det_degree F h)))

end BlockTrace
