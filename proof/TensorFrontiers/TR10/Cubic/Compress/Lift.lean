module

public import TensorFrontiers.TR10.Cubic.Compress.Slices
import Mathlib.Tactic.FinCases

/-! One interpolation rule recovers every leg and reflects the independence of selected slices. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Set Filter Topology Matrix Module
open scoped Classical

namespace TensorFrontiers.TR10.Cubic

namespace Compress

variable {n m : ℕ} {T : Tensor 3 n} {row : Fin m → Fin n} {L : Fin n → Fin m → ℂ}

def triple (m : ℕ) : Fin m × Fin m × Fin m ≃ Word 3 m where
  toFun x := ![x.1,x.2.1,x.2.2]
  invFun a := (a 0,a 1,a 2)
  left_inv := fun _ => rfl
  right_inv a := by funext i; fin_cases i <;> rfl

theorem flat_apply (T : Tensor 3 n) (a : Word 3 n) :
    flat T (a 0) (a 1) (a 2) = T a :=
  congrArg T ((triple n).right_inv a)

theorem flat_select (T : Tensor 3 n) (row : Fin m → Fin n) (i j k : Fin m) :
    flat (select row T) i j k = flat T (row i) (row j) (row k) := by
  unfold flat select
  apply congrArg T
  funext a
  fin_cases a <;> rfl

theorem flat_swap01 (hs : Symmetric T) (i j k : Fin n) :
    flat T i j k = flat T j i k := by
  rw [flat, flat, ← hs (Equiv.swap 0 1) ![j,i,k]]
  apply congrArg T
  funext a
  fin_cases a <;> rfl

theorem flat_swap02 (hs : Symmetric T) (i j k : Fin n) :
    flat T i j k = flat T k j i := by
  rw [flat, flat, ← hs (Equiv.swap 0 2) ![k,j,i]]
  apply congrArg T
  funext a
  fin_cases a <;> rfl

theorem Interpolates.middle (h : Interpolates T row L) (hs : Symmetric T) (i j k : Fin n) :
    flat T i j k = ∑ s, L j s * flat T i (row s) k := by
  rw [flat_swap01 hs i, h j]
  exact Finset.sum_congr rfl fun s _ => by rw [flat_swap01 hs (row s)]

theorem Interpolates.last (h : Interpolates T row L) (hs : Symmetric T) (i j k : Fin n) :
    flat T i j k = ∑ s, L k s * flat T i j (row s) := by
  rw [flat_swap02 hs i, h k]
  exact Finset.sum_congr rfl fun s _ => by rw [flat_swap02 hs (row s)]

def liftPair (L : Fin n → Fin m → ℂ) :
    (Fin m → Fin m → ℂ) →ₗ[ℂ] (Fin n → Fin n → ℂ) where
  toFun P i j := ∑ y, L i y * ∑ z, L j z * P y z
  map_add' P Q := by
    funext i j
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c P := by
    funext i j
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    ac_rfl

theorem Interpolates.reconstruct (h : Interpolates T row L) (hs : Symmetric T) :
    liftPair L ∘ flat (select row T) = flat T ∘ row := by
  funext x i j
  change (∑ y, L i y * ∑ z, L j z * flat (select row T) x y z) = flat T (row x) i j
  rw [h.middle hs]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [h.last hs]
  simp only [flat_select]

theorem Interpolates.concise (h : Interpolates T row L) (hs : Symmetric T)
    (hi : LinearIndependent ℂ (flat T ∘ row)) : Concise (select row T) := by
  change LinearIndependent ℂ (flat (select row T))
  apply LinearIndependent.of_comp (liftPair L)
  rwa [h.reconstruct hs]

theorem lift_triple (L : Fin n → Fin m → ℂ) (P : Tensor 3 m) (a : Word 3 n) :
    liftAll L P a = ∑ x, L (a 0) x * liftPair L (flat P x) (a 1) (a 2) := by
  rw [liftAll, ← Equiv.sum_comp (triple m), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  change _ = L (a 0) x * (∑ y, L (a 1) y * ∑ z, L (a 2) z * flat P x y z)
  rw [Fintype.sum_prod_type]
  simp only [Fin.prod_univ_three,Finset.mul_sum,mul_assoc]
  rfl

theorem Interpolates.lift (h : Interpolates T row L) (hs : Symmetric T) :
    liftAll L (select row T) = T := by
  funext a
  rw [lift_triple, ← flat_apply T a, h (a 0)]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hx : liftPair L (flat (select row T) x) = flat T (row x) :=
    congrFun (h.reconstruct hs) x
  rw [hx]

end Compress

end TensorFrontiers.TR10.Cubic
