import BlockTraceTable
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Degree.Lemmas

noncomputable section
namespace BlockTrace

open Polynomial

variable {K R : Type*} [Field K] [CommRing R] {w S : R} {b m k a : ℕ}

def replaceZ (a : ℕ) (P : K[X][X]) := P.comp (C (X^a)-X)

theorem replace_degree (a : ℕ) (P : K[X][X]) :
    (replaceZ a P).natDegree ≤ P.natDegree := by
  have h : (C ((X:K[X])^a)-X).natDegree ≤ 1 :=
    le_trans (natDegree_sub_le _ _) (max_le (by simp) natDegree_X_le)
  exact le_trans natDegree_comp_le (by simpa using Nat.mul_le_mul_left P.natDegree h)

theorem replace_at (f : K →+* R) (a : ℕ) (u z : R) (P : K[X][X]) :
    two f u (u^a-z) (replaceZ a P) = two f u z P := by
  unfold two replaceZ
  change eval₂ (eval₂RingHom f u) (u^a-z) (P.comp _) = _
  have e : (eval₂RingHom f u) X = u := eval₂_X ..
  rw [eval₂_comp,eval₂_sub,eval₂_C,eval₂_X,map_pow,e,sub_sub_cancel]
  rfl

theorem arbitrary_minor (hw : Small w) (hs : IsUnit S) (ha : 2 ≤ a)
    (hu : IsUnit (a:R)) (f : K →+* R) (F : Matrix (Fin k) (Fin k) K[X][X])
    (h : ∀ i j, (F i j).natDegree ≤ m-1) {d : ℕ} (ht : d*(m-1)<b) (hk : k≤d) :
    agrees w (F.map (two f (power a b w S) (w^(a*b)))).det
      (F.map (two f (power a b w 1) (w^(a*b)))).det := by
  have H := minor_agrees hw hs ha hu f (F.map (replaceZ a))
    (fun i j => (replace_degree _ _).trans (h i j)) ht hk
  have mapeq (c : R) : (F.map (replaceZ a)).map (point f a b w c) =
      F.map (two f (power a b w c) (w^(a*b))) := by
    ext i j
    exact replace_at _ _ _ _ _
  rwa [mapeq,mapeq] at H

end BlockTrace
