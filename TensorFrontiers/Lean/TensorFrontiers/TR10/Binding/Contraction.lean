module

public import TensorFrontiers.TR10.Model
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Topology.Instances.Matrix

/-! Polynomial identities for two-slot contractions of a complex CP tensor.
The coefficient array can be arbitrary on the contracted slots. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Matrix Set
open scoped Classical

namespace TensorFrontiers.TR10.Binding

variable {d n r : ℕ}

/-- The two index maps select the rows and columns of a proposed minor.
No injectivity hypothesis is needed when the determinant is nonzero. -/
structure Probe (d n r : ℕ) where
  k : Fin d
  weight : Tensor d n
  row : Fin r → Fin n
  col : Fin r → Fin n

/-- Contraction with selected columns. The coefficient on a word is summed
over its two overwritten coordinates as well. -/
def slab (i : Fin d) (p : Probe d n r) (S : Tensor d n) : Matrix (Fin n) (Fin r) ℂ :=
  Matrix.of fun x y => ∑ a, p.weight a *
    S (Function.update (Function.update a i x) p.k (p.col y))

def minor (i : Fin d) (p : Probe d n r) (S : Tensor d n) : Matrix (Fin r) (Fin r) ℂ :=
  (slab i p S).submatrix p.row id

/-- A reference slot and the slot being changed are distinct from the
witness slot. Different slots may use different probes. -/
def Linked (T : Tensor d n) (r : ℕ) (a i : Fin d) : Prop :=
  ∃ p : Probe d n r, p.k ≠ a ∧ p.k ≠ i ∧ (minor i p T).det ≠ 0

def exchange (i a : Fin d) (S : Tensor d n) : Tensor d n :=
  fun w => S (w ∘ Equiv.swap i a)

theorem exchange_eq {T : Tensor d n} (hT : Symmetric T) (i a : Fin d) :
    exchange i a T = T := funext (hT _)

def exchangeFactors (i a : Fin d) (A : Factors d n r) : Factors d n r :=
  fun j t => A j (Equiv.swap i a t)

theorem exchange_cp (i a : Fin d) (A : Factors d n r) :
    exchange i a (cp A) = cp (exchangeFactors i a A) := by
  funext w
  unfold exchange cp
  refine Finset.sum_congr rfl fun j _ => ?_
  simpa only [exchangeFactors, Function.comp_apply, Equiv.swap_apply_self] using
    (Equiv.prod_comp (Equiv.swap i a) (fun s => A j s ((w ∘ Equiv.swap i a) s))).symm

def side (A : Factors d n r) (i : Fin d) : Matrix (Fin n) (Fin r) ℂ :=
  Matrix.of fun x j => A j i x

def rows (A : Factors d n r) (i : Fin d) (f : Fin r → Fin n) :
    Matrix (Fin r) (Fin r) ℂ :=
  (side A i).submatrix f id

def right (A : Factors d n r) (p : Probe d n r) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun j y => A j p.k (p.col y)

def coeff (A : Factors d n r) (i : Fin d) (p : Probe d n r) (j : Fin r) : ℂ :=
  ∑ w, p.weight w * ∏ t ∈ (univ.erase p.k).erase i, A j t (w t)

theorem split_product (f : Fin d → Fin n → ℂ) (w : Word d n)
    (i k : Fin d) (h : k ≠ i) (x y : Fin n) :
    (∏ t, f t (Function.update (Function.update w i x) k y t)) =
    f i x * (∏ t ∈ (univ.erase k).erase i, f t (w t)) * f k y := by
  rw [← Finset.prod_erase_mul _ _ (mem_univ k)]
  rw [← Finset.mul_prod_erase _ _ (mem_erase.mpr ⟨h.symm, mem_univ i⟩)]
  simp only [Function.update_self, Function.update_of_ne h.symm]
  congr 2
  refine Finset.prod_congr rfl fun t ht => ?_
  rw [Function.update_of_ne (mem_erase.mp (mem_erase.mp ht).2).1,
    Function.update_of_ne (mem_erase.mp ht).1]

theorem slab_cp (A : Factors d n r) (i : Fin d) (p : Probe d n r) (h : p.k ≠ i) :
    slab i p (cp A) = side A i * diagonal (coeff A i p) * right A p := by
  ext x y
  rw [Matrix.mul_apply]
  simp only [slab, of_apply, cp, Matrix.mul_diagonal, coeff, side, right]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [split_product (A j) w i p.k h]
  ac_rfl

theorem minor_cp (A : Factors d n r) (i : Fin d) (p : Probe d n r) (h : p.k ≠ i) :
    minor i p (cp A) = rows A i p.row * diagonal (coeff A i p) * right A p := by
  rw [minor, slab_cp A i p h]
  rfl

/-- Clearing the inverse by an adjugate works even on singular approximants. -/
theorem bind_matrix (X : Matrix (Fin n) (Fin r) ℂ) (L Y : Matrix (Fin r) (Fin r) ℂ)
    (u v : Fin r → ℂ) :
    (X * diagonal v * Y * (L * diagonal u * Y).adjugate) * L =
      Y.det • (L.det • (X * diagonal v * (diagonal u).adjugate)) := by
  rw [adjugate_mul_distrib, adjugate_mul_distrib]
  rw [Matrix.mul_assoc _ _ (Y.adjugate * _), ← Matrix.mul_assoc Y,
    Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_assoc _ _ L, Matrix.mul_assoc _ _ L,
    Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul]

theorem project_matrix (X : Matrix (Fin n) (Fin r) ℂ)
    (L Y : Matrix (Fin r) (Fin r) ℂ) :
    (X * Y * (L * Y).adjugate) * L = (L * Y).det • X := by
  rw [adjugate_mul_distrib, Matrix.mul_assoc _ _ (Y.adjugate * _),
    ← Matrix.mul_assoc Y, Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.adjugate_mul,
    Matrix.mul_smul, Matrix.mul_one, Matrix.det_mul, smul_smul, mul_comm Y.det]

end TensorFrontiers.TR10.Binding
