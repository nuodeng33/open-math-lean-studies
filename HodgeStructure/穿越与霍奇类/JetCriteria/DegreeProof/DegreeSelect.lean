import DegreeResidual
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Produce an augmented minor from an actual kernel-to-cokernel signal. -/
namespace DegreeSelect
open Module Polynomial

variable {k U V : Type*} [Field k] [AddCommGroup U] [Module k U]
    [AddCommGroup V] [Module k V] {r : ℕ}

theorem select (A D : U →ₗ[k] V) (b : Basis (Fin r) k A.range) (a : U)
    (ha : A a = 0) (hd : D a ∉ A.range) :
    ∃ (L : Fin (r+1) → (V →ₗ[k] k)) (x : Fin (r+1) → U),
      (∀ i, L i (A (x 0)) = 0) ∧
      (∀ i (j : Fin r), L i (A (x j.succ)) = if i = j.succ then 1 else 0) ∧
      L 0 (D (x 0)) ≠ 0 := by
  obtain ⟨z,hz,hn⟩ := Submodule.exists_le_ker_of_notMem hd
  choose W hW using fun i => (b.coord i).exists_extend
  choose y hy using fun i => (b i).property
  refine ⟨Fin.cons z W, Fin.cons a y, ?_,?_,?_⟩
  · intro i
    simp [ha]
  · intro i j
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero,Fin.cons_succ,ite_eq_right (Ne.symm j.succ_ne_zero)]
      exact hn (LinearMap.mem_range_self A (y j))
    | succ i =>
      simp only [Fin.cons_succ,Fin.succ_inj,hy]
      have h := LinearMap.congr_fun (hW i) (b j)
      rw [LinearMap.comp_apply,Submodule.subtype_apply,Basis.coord_apply,
          Basis.repr_self_apply] at h
      simpa only [eq_comm] using h
  · simpa using hz

def sample (F : U → (V →ₗ[k] k) → k[X])
    (L : Fin (r+1) → (V →ₗ[k] k)) (x : Fin (r+1) → U) :
    Matrix (Fin (r+1)) (Fin (r+1)) k[X] :=
  Matrix.of fun i j => F (x j) (L i)

theorem certificate (A D : U →ₗ[k] V) (b : Basis (Fin r) k A.range) (a : U)
    (ha : A a = 0) (hd : D a ∉ A.range)
    (F : U → (V →ₗ[k] k) → k[X])
    (center : ∀ x u, (F x u).coeff 0 = u (A x))
    (slope : ∀ x u, (F x u).coeff 1 = u (D x))
    {d δ e s W t p : ℕ}
    (bound : ∀ x u, (F x u).natDegree ≤ δ)
    (vanish : ∀ (L : Fin (r+1) → (V →ₗ[k] k)) (x : Fin (r+1) → U),
      (r+1)*δ < d → (sample F L x).det.coeff 1 = 0)
    (bezout : s * δ ≤ W * e)
    (he : 0 < e)
    (smallA : ((r+1)*W)^2 * e < d^2)
    (smallB : 2*(p+3)*((r+1)*W)*e < d^2)
    (hr : t+e ≤ s*d)
    (hindex : (s*(d+1-s))*t ≤ t^2) :
    s^2 < e ∧ 2*(p+3)*s < d ∧ t = 0 := by
  obtain ⟨L,x,h₀,h₁,h₂⟩ := select A D b a ha hd
  exact DegreeResidual.surface (sample F L x)
    (fun i => (center _ _).trans (h₀ i))
    (fun i j => (center _ _).trans (h₁ i j))
    (ne_of_eq_of_ne (slope _ _) h₂)
    (fun i j => bound (x j) (L i)) (vanish L x) bezout he smallA smallB hr hindex

end DegreeSelect
