import RhoCommon
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

open Polynomial Module Module.End
open scoped Polynomial
noncomputable section
namespace ConvolutionCheck

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

theorem orbit {a b : K} {m : ℕ} (hm : 0 < m)
    (ha : IsPrimitiveRoot a m) (hb : IsPrimitiveRoot b m)
    (p : ℚ[X]) (hp : (p.map (algebraMap ℚ K)).IsRoot b) :
    (p.map (algebraMap ℚ K)).IsRoot a := by
  have hh : aeval b p = 0 := by
    rw [aeval_def,eval₂_eq_eval_map]
    exact hp
  obtain ⟨q,hq⟩ := minpoly.dvd ℚ b hh
  rw [IsRoot, ← eval₂_eq_eval_map,← aeval_def,hq,← cyclotomic_eq_minpoly_rat hb hm,
    cyclotomic_eq_minpoly_rat ha hm,map_mul,minpoly.aeval,zero_mul]

/-- One rational characteristic polynomial with one primitive root
propagates it to the other endpoint. No pairwise matching is assumed. -/
theorem common [FiniteDimensional K V] (A B C : V →ₗ[K] V) (u : V) (f : Dual K V)
    (h : ∀ v, C v - v = f v • u) (he : ∀ v, A (C v) = B v)
    {m : ℕ} (hm : 0 < m) {a b : K}
    (ha : IsPrimitiveRoot a m) (hb : IsPrimitiveRoot b m)
    (ea : HasEigenvalue A a) (eb : HasEigenvalue B.dualMap b)
    (p : ℚ[X]) (hp : B.dualMap.charpoly = p.map (algebraMap ℚ K)) :
    (∃ x : V, x ≠ 0 ∧ A x = a • x ∧ B x = a • x) ∨
     ∃ l : Dual K V, l ≠ 0 ∧ (∀ v, l (A v) = a*l v) ∧ (∀ v, l (B v) = a*l v) := by
  have ea' : HasEigenvalue B.dualMap a := by
    rw [hasEigenvalue_iff_isRoot_charpoly,hp] at eb ⊢
    exact orbit hm ha hb p eb
  obtain ⟨x,hx⟩ := ea.exists_hasEigenvector
  obtain ⟨l,hl⟩ := ea'.exists_hasEigenvector
  have hh (v : V) : l (B v) = a*l v := by
    rw [← LinearMap.dualMap_apply,hl.apply_eq_smul,LinearMap.smul_apply,smul_eq_mul]
  rcases three_points A B C u f h he a x l hx.apply_eq_smul hh with h₁ | h₂
  · exact Or.inl ⟨x,hx.2,hx.apply_eq_smul,h₁⟩
  · exact Or.inr ⟨l,hl.2,h₂,hh⟩

end ConvolutionCheck
end