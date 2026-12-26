module

public import TensorFrontiers.TR10.Basic
public import TensorFrontiers.TR10.Binding
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Multilinear evaluation, coordinates and changes of basis for CP sums. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Set Filter Topology Matrix Module
open scoped Classical

namespace TensorFrontiers.TR10.HighDegree

variable {d n r : ℕ}

abbrev Space (n : ℕ) := Fin n → ℂ
abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev Config (d n : ℕ) := Fin d → Space n
abbrev Table (d n r : ℕ) := Word d n → Space r
abbrev Family (d n r : ℕ) :=
  MultilinearMap (RingHom.id ℂ) (fun _ : Fin d => Space n) (Space r)

def weight (x : Config d n) (w : Word d n) : ℂ := ∏ i, x i (w i)

def ev (T : Tensor d n) (x : Config d n) : ℂ :=
  ∑ w, T w * weight x w

def basisWord (w : Word d n) : Config d n :=
  fun i j => if j = w i then 1 else 0

theorem basis_weight (v w : Word d n) : weight (basisWord w) v =
    if v = w then 1 else 0 := by
  by_cases e : v = w
  · subst v
    simp [weight, basisWord]
  rw [ite_eq_right e]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp e
  exact Finset.prod_eq_zero (mem_univ i) (by simp [basisWord, hi])

@[simp] theorem ev_basis (T : Tensor d n) (w : Word d n) :
    ev T (basisWord w) = T w := by
  simp [ev, basis_weight]

theorem weight_update [DecidableEq (Fin d)] (x : Config d n) (w : Word d n) (i : Fin d) (a : Space n) :
    weight (Function.update x i a) w = a (w i) * ∏ j ∈ univ.erase i, x j (w j) := by
  rw [weight, ← Finset.mul_prod_erase _ _ (mem_univ i), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]

theorem ev_symmetric {T : Tensor d n} (hs : Symmetric T)
    (π : Equiv.Perm (Fin d)) (x : Config d n) : ev T (x ∘ π) = ev T x := by
  let e : Equiv.Perm (Word d n) :=
    { toFun := fun w => w ∘ π
      invFun := fun w => w ∘ π.symm
      left_inv := by intro w; funext t; simp
      right_inv := by intro w; funext t; simp }
  unfold ev
  rw [← Equiv.sum_comp e (fun w => T w * weight (x ∘ π) w)]
  refine Finset.sum_congr rfl fun w _ => ?_
  change T (w ∘ π) * _ = _
  rw [hs π w]
  exact congrArg (T w * ·) (Equiv.prod_comp π fun t => x t (w t))

def packet (E : Table d n r) : Family d n r where
  toFun x j := ev (fun w => E w j) x
  map_update_add' x i a b := by
    funext j
    simp only [ev, Pi.add_apply, weight_update, add_mul, mul_add, sum_add_distrib]
  map_update_smul' x i z a := by
    funext j
    simp only [ev, weight_update, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ac_rfl

theorem packet_apply (E : Table d n r) (x : Config d n) (j : Fin r) :
    packet E x j = ev (fun w => E w j) x := rfl

theorem packet_sum (E : Table d n r) (x : Config d n) :
    packet E x = ∑ w, weight x w • E w := by
  funext j
  simp only [packet_apply, ev, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

@[simp] theorem packet_basis (E : Table d n r) (w : Word d n) :
    packet E (basisWord w) = E w := by
  funext j
  exact ev_basis (fun v => E v j) w

theorem packet_cont (E : Table d n r) : Continuous (fun x => packet E x) := by
  simp_rw [packet_sum]
  unfold weight
  fun_prop

theorem packet_cont_left (x : Config d n) :
    Continuous (fun E : Table d n r => packet E x) := by
  simp_rw [packet_sum]
  fun_prop

theorem packet_row {T : Tensor d n} {E : Table d n r} {l : Space r}
    (hl : ∀ w, l ⬝ᵥ E w = T w) (x : Config d n) :
    l ⬝ᵥ packet E x = ev T x := by
  rw [packet_sum, dotProduct_sum]
  simp only [dotProduct_smul, smul_eq_mul, hl, ev]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

def columns (A : Factors d n r) : Table d n r :=
  fun w j => ∏ i, A j i (w i)

theorem columns_apply (A : Factors d n r) (x : Config d n) (j : Fin r) :
    packet (columns A) x j = ∏ i, A j i ⬝ᵥ x i := by
  rw [packet_apply, ev]
  simp only [columns, weight, dotProduct, Fintype.prod_sum, Finset.prod_mul_distrib]

theorem packet_matrix (E : Table d n r) (x : Config d n) (B : Sq r) :
    packet (fun w => B *ᵥ E w) x = B *ᵥ packet E x := by
  simp only [packet_sum, Matrix.mulVec_sum, Matrix.mulVec_smul]

theorem ev_powers (P : Powers n r) (x : Config d n) :
    ev (powers d P) x = ∑ j, P.1 j * ∏ i, P.2 j ⬝ᵥ x i := by
  simp only [ev, powers, weight, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [dotProduct, Fintype.prod_sum, Finset.prod_mul_distrib, Finset.mul_sum, mul_assoc]

end TensorFrontiers.TR10.HighDegree
