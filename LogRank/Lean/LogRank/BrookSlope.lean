module

public import LogRank.BrookBase
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Ideal.Operations

/-! A real derivative through linear functionals avoids choosing a norm on the auxiliary algebra. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J] {R : Type} [CommRing R] [Algebra ℝ R]
    {d k m n : ℕ} {t : ℝ} {P : Ideal R} {x y : I → R} {M : Matrix I (I × I) ℝ}

section
variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {a b : ℝ → E} {a' b' : E}

/-- Weak differentiation of finite coefficient arrays. -/
def Tangent (a : ℝ → E) (a' : E) (t : ℝ) : Prop :=
  ∀ L : E →ₗ[ℝ] ℝ, HasDerivAt (fun s => L (a s)) (L a') t

theorem Tangent.const (r : E) : Tangent (fun _ => r) 0 t := by
  intro L
  rw [map_zero]
  exact hasDerivAt_const _ _

theorem Tangent.map (ha : Tangent a a' t) (L : E →ₗ[ℝ] F) :
    Tangent (fun u => L (a u)) (L a') t := fun e => ha (e.comp L)

theorem Tangent.add (ha : Tangent a a' t) (hb : Tangent b b' t) :
    Tangent (fun u => a u + b u) (a'+b') t := by
  intro L
  simp only [map_add]
  exact (ha L).add (hb L)

theorem Tangent.sub (ha : Tangent a a' t) (hb : Tangent b b' t) :
    Tangent (fun u => a u - b u) (a'-b') t := by
  intro L
  simp only [map_sub]
  exact (ha L).sub (hb L)

theorem Tangent.neg (ha : Tangent a a' t) :
    Tangent (fun u => -a u) (-a') t := by
  intro L
  simp only [map_neg]
  exact (ha L).neg

theorem Tangent.scale (ha : Tangent a a' t) (r : ℝ) :
    Tangent (fun u => r • a u) (r • a') t := by
  intro L
  simp only [map_smul,smul_eq_mul]
  exact (ha L).const_mul r

theorem Tangent.smul {r : ℝ → ℝ} {r' : ℝ} (ha : Tangent a a' t)
    (hr : HasDerivAt r r' t) :
    Tangent (fun u => r u • a u) (r' • a t + r t • a') t := by
  intro L
  simp only [map_smul,smul_eq_mul,map_add]
  exact hr.mul (ha L)

omit [Fintype I] in
theorem Tangent.sum {s : Finset I} {f : ℝ → I → E} {g : I → E}
    (h : ∀ i ∈ s, Tangent (fun u => f u i) (g i) t) :
    Tangent (fun u => ∑ i ∈ s, f u i) (∑ i ∈ s, g i) t := by
  intro L
  simp only [map_sum]
  exact HasDerivAt.fun_sum (fun i hi => h i hi L)

theorem Tangent.unique [FiniteDimensional ℝ E] (ha : Tangent a a' t)
    (hb : Tangent a b' t) : a' = b' := by
  let B := Module.finBasis ℝ E
  rw [← B.sum_repr a',← B.sum_repr b']
  exact sum_congr rfl fun i _ => congrArg (fun x : ℝ => x • B i)
    ((ha (B.coord i)).unique (hb (B.coord i)))

theorem Tangent.of_pi {v : ℝ → I → E} {w : I → E}
    (h : ∀ i, Tangent (fun s => v s i) (w i) t) :
    Tangent v w t := by
  let L := fun i : I => LinearMap.single ℝ (fun _ : I => E) i
  have hb (x : I → E) : ∑ i, (L i) (x i) = x := by
    funext i
    simp [L,Finset.sum_apply,Pi.single_apply]
  have hh : Tangent (fun u => ∑ i, L i (v u i)) (∑ i, L i (w i)) t :=
    Tangent.sum fun i _ => (h i).map (L i)
  simpa only [hb] using hh

omit [Fintype I] in
theorem Tangent.coord {v : ℝ → I → E} {w : I → E} (h : Tangent v w t) (i : I) :
    Tangent (fun s => v s i) (w i) t := h.map (LinearMap.proj i)
end

end LogRank.Square.Fast.Brook
