module

public import TensorFrontiers.TR10.Binding.Contraction

/-! Acting on a single slot, with the transformation computed on the original
input. Only the determinant of the target is used for normalization. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Matrix Set
open scoped Classical

namespace TensorFrontiers.TR10.Binding

variable {d n r : ℕ}

def act (i : Fin d) (p : Probe d n r) (M : Matrix (Fin n) (Fin r) ℂ)
    (U : Tensor d n) : Tensor d n :=
  fun w => ∑ s, M (w i) s * U (Function.update w i (p.row s))

def operator (i : Fin d) (p : Probe d n r) (S V : Tensor d n) :
    Matrix (Fin n) (Fin r) ℂ :=
  slab i p V * (minor i p S).adjugate

theorem act_cp (A : Factors d n r) (i : Fin d) (p : Probe d n r)
    (M : Matrix (Fin n) (Fin r) ℂ) (w : Word d n) :
    act i p M (cp A) w =
      ∑ j, (M * rows A i p.row) (w i) j * ∏ t ∈ univ.erase i, A j t (w t) := by
  simp only [act, cp, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.mul_prod_erase _ _ (mem_univ i), Function.update_self, mul_assoc]
  change _ = M (w i) s * (A j i (p.row s) * _)
  congr 2
  exact Finset.prod_congr rfl fun t ht => by rw [Function.update_of_ne (mem_erase.mp ht).1]

theorem project_cp (A : Factors d n r) (i : Fin d) (p : Probe d n r) (hi : p.k ≠ i) :
    act i p (operator i p (cp A) (cp A)) (cp A) =
      (minor i p (cp A)).det • cp A := by
  funext w
  rw [act_cp, operator, slab_cp A i p hi, minor_cp A i p hi,
    Matrix.mul_assoc (side A i), Matrix.mul_assoc (rows A i p.row), project_matrix]
  simp only [Pi.smul_apply, smul_eq_mul, cp, Matrix.smul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, ← Finset.mul_prod_erase _ _ (mem_univ i)]
  rfl

theorem bind_columns (A : Factors d n r) (i a : Fin d) (p : Probe d n r)
    (hi : p.k ≠ i) (ha : p.k ≠ a) :
    ∃ g : Fin r → ℂ, ∀ (x : Fin n) (j : Fin r),
      (operator i p (cp A) (exchange i a (cp A)) * rows A i p.row) x j =
        g j * A j a x := by
  have hR : right (exchangeFactors i a A) p = right A p := by
    ext j y
    simp only [right, of_apply, exchangeFactors, Equiv.swap_apply_of_ne_of_ne hi ha]
  have hL : side (exchangeFactors i a A) i = side A a := by
    ext x j
    simp only [side, of_apply, exchangeFactors, Equiv.swap_apply_left]
  rw [operator, exchange_cp, slab_cp _ _ _ hi, minor_cp _ _ _ hi, hR, hL, bind_matrix]
  refine ⟨fun j => (right A p).det * (rows A i p.row).det *
    coeff (exchangeFactors i a A) i p j * ∏ t ∈ univ.erase j, coeff A i p t, ?_⟩
  intro x j
  simp only [adjugate_diagonal, Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal,
    side, of_apply]
  ac_rfl

theorem continuous_slab (i : Fin d) (p : Probe d n r) :
    Continuous (slab i p) := by
  refine continuous_matrix fun x y => ?_
  simp only [slab, of_apply]
  exact continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_apply _)

theorem continuous_minor (i : Fin d) (p : Probe d n r) :
    Continuous (minor i p) :=
  (continuous_slab i p).matrix_submatrix p.row id

theorem continuous_operator (i : Fin d) (p : Probe d n r)
    {V : Tensor d n → Tensor d n} (hV : Continuous V) :
    Continuous fun S => operator i p S (V S) :=
  ((continuous_slab i p).comp hV).matrix_mul (continuous_minor i p).matrix_adjugate

theorem continuous_act (i : Fin d) (p : Probe d n r)
    {M : Tensor d n → Matrix (Fin n) (Fin r) ℂ} {U : Tensor d n → Tensor d n}
    (hM : Continuous M) (hU : Continuous U) :
    Continuous fun S => act i p (M S) (U S) := by
  refine continuous_pi fun w => continuous_finsetSum _ fun s _ => ?_
  exact (hM.matrix_elem _ _).mul ((continuous_apply _).comp hU)

theorem project_border {T : Tensor d n} (hT : Border T r) (i : Fin d)
    (p : Probe d n r) (hi : p.k ≠ i) :
    act i p (operator i p T T) T = (minor i p T).det • T := by
  let L : Tensor d n → Tensor d n := fun S => act i p (operator i p S S) S
  let R : Tensor d n → Tensor d n := fun S => (minor i p S).det • S
  have hL : Continuous L :=
    continuous_act i p (continuous_operator i p continuous_id) continuous_id
  have hR : Continuous R := (continuous_minor i p).matrix_det.smul continuous_id
  refine (closure_minimal ?_ (isClosed_eq hL hR)) hT
  rintro _ ⟨A, rfl⟩
  exact project_cp A i p hi

/-- A single polynomial substitution with a constant scalar denominator. -/
def bind (T : Tensor d n) (i a : Fin d) (p : Probe d n r) (S U : Tensor d n) :
    Tensor d n :=
  (minor i p T).det⁻¹ • act i p (operator i p S (exchange i a S)) U

theorem bind_self {T : Tensor d n} (hT : Border T r) (hs : Symmetric T)
    (i a : Fin d) (p : Probe d n r) (hi : p.k ≠ i) (hp : (minor i p T).det ≠ 0) :
    bind T i a p T T = T := by
  rw [bind, exchange_eq hs, project_border hT i p hi, inv_smul_smul₀ hp]

theorem continuous_bind (T : Tensor d n) (i a : Fin d) (p : Probe d n r)
    {U : Tensor d n → Tensor d n} (hU : Continuous U) :
    Continuous fun S => bind T i a p S (U S) := by
  have hE : Continuous (exchange i a : Tensor d n → Tensor d n) :=
    continuous_pi fun _ => continuous_apply _
  have hc : Continuous (fun _ : Tensor d n => (minor i p T).det⁻¹) := continuous_const
  exact hc.smul (continuous_act i p (continuous_operator i p hE) hU)

end TensorFrontiers.TR10.Binding
