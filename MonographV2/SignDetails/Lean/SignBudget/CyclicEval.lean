module

public import SignBudget.CyclicSeed
public import Mathlib.LinearAlgebra.Vandermonde

@[expose] public section

set_option autoImplicit false
open MvPolynomial Matrix
noncomputable section
namespace SignBudget.Pencil

/-!
# Cyclicity at the diagonal specialization

Apply the evaluation functionals to the full Krylov matrix. The product
is a Vandermonde matrix with a simultaneous reindexing of rows and columns.
-/

/-- Successive iterates of e, ordered by a fixed enumeration of the index type. -/
def krylov {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (e : ι → R) : Matrix ι ι R :=
  Matrix.of (fun i j => ((A ^ ((Fintype.equivFin ι j).val)) *ᵥ e) i)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem map_krylov {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (A : Matrix ι ι R) (e : ι → R) :
    (krylov A e).map φ = krylov (A.map φ) (φ ∘ e) := by
  ext i j
  simp only [krylov, of_apply, Matrix.map_apply, RingHom.map_mulVec, Matrix.map_pow]

private theorem pair_pow {A : Matrix ι ι ℂ} {v e : ι → ℂ} {x : ℂ}
    (hx : v ᵥ* A = x • v) (hv : v ⬝ᵥ e = 1) (n : ℕ) :
    v ⬝ᵥ ((A^n) *ᵥ e) = x^n := by
  induction n with
  | zero => simpa using hv
  | succ n ih =>
    rw [pow_succ', ← mulVec_mulVec, dotProduct_mulVec, hx, smul_dotProduct, ih,
        smul_eq_mul, pow_succ']

private theorem eigen_rows {A : Matrix ι ι ℂ} {e x : ι → ℂ}
    (hinj : Function.Injective x)
    (h : ∀ i, ∃ v : ι → ℂ, v ᵥ* A = x i • v ∧ v ⬝ᵥ e = 1) :
    ∃ B : Matrix ι ι ℂ, B.det ≠ 0 ∧ (krylov A e).det ≠ 0 ∧ B*A = diagonal x*B := by
  choose v hA hv using h
  let B := Matrix.of v
  let σ := Fintype.equivFin ι
  let W := vandermonde (x ∘ σ.symm)
  have hW : W.det ≠ 0 := det_vandermonde_ne_zero_iff.mpr (hinj.comp σ.symm.injective)
  have hBW : B * krylov A e = W.submatrix σ σ := by
    ext i j
    rw [submatrix_apply]
    simp only [W, vandermonde_apply, Function.comp_apply, Equiv.symm_apply_apply]
    exact pair_pow (hA i) (hv i) (σ j).val
  have hdet : B.det * (krylov A e).det ≠ 0 := by
    rw [← det_mul,hBW,det_submatrix_equiv_self]
    exact hW
  refine ⟨B,left_ne_zero_of_mul hdet,right_ne_zero_of_mul hdet,?_⟩
  ext i j
  rw [diagonal_mul]
  exact congrFun (hA i) j

theorem det_krylov_of_eval {A : Matrix ι ι ℂ} {e x : ι → ℂ}
    (hinj : Function.Injective x)
    (h : ∀ i, ∃ v : ι → ℂ, v ᵥ* A = x i • v ∧ v ⬝ᵥ e = 1) :
    (krylov A e).det ≠ 0 := by
  obtain ⟨_,_,hk,_⟩ := eigen_rows hinj h
  exact hk

theorem det_of_eval {A : Matrix ι ι ℂ} {e x : ι → ℂ}
    (hinj : Function.Injective x) (hzero : ∀ i, x i ≠ 0)
    (h : ∀ i, ∃ v : ι → ℂ, v ᵥ* A = x i • v ∧ v ⬝ᵥ e = 1) :
    A.det ≠ 0 := by
  obtain ⟨B,hB,_,heq⟩ := eigen_rows hinj h
  have hx : (diagonal x).det ≠ 0 := by
    rw [det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hzero i
  have hBA : (B*A).det ≠ 0 := by
    rw [heq,det_mul]
    exact mul_ne_zero hx hB
  rw [det_mul] at hBA
  exact right_ne_zero_of_mul hBA

variable {d r : ℕ}

theorem grid_det_krylov (hd : 0 < d)
    {A : Matrix (Grid d r) (Grid d r) ℂ} {e : Grid d r → ℂ}
    (h : ∀ g : Grid d r, ∃ v : Grid d r → ℂ, v ᵥ* A = gridValue g • v ∧ v ⬝ᵥ e = 1) :
    (krylov A e).det ≠ 0 :=
  det_krylov_of_eval (gridValue_injective hd) h

theorem grid_det (hd : 0 < d) (hr : 0 < r)
    {A : Matrix (Grid d r) (Grid d r) ℂ} {e : Grid d r → ℂ}
    (h : ∀ g : Grid d r, ∃ v : Grid d r → ℂ, v ᵥ* A = gridValue g • v ∧ v ⬝ᵥ e = 1) :
    A.det ≠ 0 :=
  det_of_eval (gridValue_injective hd) (gridValue_ne_zero hd hr) h

theorem grid_det_krylov_real (hd : 0 < d)
    {A : Matrix (Grid d r) (Grid d r) ℝ} {e : Grid d r → ℝ}
    (h : ∀ g : Grid d r, ∃ v : Grid d r → ℂ,
       v ᵥ* A.map (algebraMap ℝ ℂ) = gridValue g • v ∧
       v ⬝ᵥ ((algebraMap ℝ ℂ) ∘ e) = 1) :
    (krylov A e).det ≠ 0 := by
  have hdet := grid_det_krylov hd h
  rw [← map_krylov, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at hdet
  exact fun hzero => hdet (by rw [hzero,map_zero])

theorem grid_det_real (hd : 0 < d) (hr : 0 < r)
    {A : Matrix (Grid d r) (Grid d r) ℝ} {e : Grid d r → ℝ}
    (h : ∀ g : Grid d r, ∃ v : Grid d r → ℂ,
       v ᵥ* A.map (algebraMap ℝ ℂ) = gridValue g • v ∧
       v ⬝ᵥ ((algebraMap ℝ ℂ) ∘ e) = 1) :
    A.det ≠ 0 := by
  have hdet := grid_det hd hr h
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det] at hdet
  exact fun hzero => hdet (by rw [hzero,map_zero])

end SignBudget.Pencil
