module

public import TensorFrontiers.TR19.Reduction.Sharp

/-! The smaller tensor ratio tests the existence of a norm-preserving multilinear map. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TensorFrontiers.TR19

open Pencil Square Hurwitz
open scoped Matrix

variable {a k p q d : ℕ}

namespace Reduction

open Extension

def singleton (k : ℕ) : Fin k ≃ Index ![k] where
  toFun j := idx k ![] (j, fun i => Fin.elim0 i)
  invFun a := a 0
  left_inv _ := rfl
  right_inv a := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact Fin.elim0 j

def unary (x : V k) : Tensor ![k] := fun b => x (b 0)

theorem exists_unary (T : Tensor ![k]) : ∃ x, T = unary x := by
  refine ⟨fun j => T (singleton k j),?_⟩
  funext b
  exact (congrArg T ((singleton k).apply_symm_apply b)).symm

theorem unary_sq (x : V k) : frobSq ![k] (unary x) = vecSq x := by
  unfold frobSq
  rw [← (singleton k).sum_comp]
  rfl

theorem unary_contract (x y : V k) :
    contract ![k] (unary x) (args k ![] (y, fun i => Fin.elim0 i)) = x ⬝ᵥ y := by
  unfold contract
  rw [← (singleton k).sum_comp]
  simp_rw [Fin.prod_univ_one]
  rfl

theorem unary_pos (hk : 0 < k) : ∀ i, 0 < ![k] i :=
  prepend_pos (n := ![]) hk (fun i => Fin.elim0 i)

theorem unary_bound (hk : 0 < k) (T : Tensor ![k]) (ht : spectral ![k] T ≤ 1) :
    frobSq ![k] T ≤ 1 := by
  obtain ⟨x,rfl⟩ := exists_unary T
  rw [unary_sq]
  by_cases hx : x = 0
  · simp [hx,vecSq]
  obtain ⟨s,v,hs,hv,rfl⟩ := unit_scale x hx
  have hh := (abs_contract_le_spectral ![k] (unary_pos hk) (unary (s • v)) _
    ((unit_args k ![] v (fun i => Fin.elim0 i)).mpr ⟨hv,fun i => Fin.elim0 i⟩)).trans ht
  rw [unary_contract,smul_dotProduct,smul_eq_mul,dot_self,hv,mul_one,abs_of_pos hs] at hh
  rw [vecSq_smul,hv,mul_one]
  exact pow_le_one₀ hs.le hh

theorem unary_value {n : Fin d → ℕ} (f : Index n → V k) (x : Inputs n) :
    value n (fun i => unary (f i)) x = unary (value n f x) := by
  have he (t : Fin k) : value n f x t = ∑ i, coord x i • f i t := by
    simp only [value,Finset.sum_apply,Pi.smul_apply]
  funext j
  exact (show value n (fun i => unary (f i)) x j = ∑ i, coord x i • f i (j 0) by
    simp only [value,unary,Finset.sum_apply,Pi.smul_apply]).trans (he (j 0)).symm

def Preserves (L : List ℕ) (k : ℕ) : Prop :=
  ∃ f : Index (shape L) → V k, ∀ x, unitInputs (shape L) x → vecSq (value (shape L) f x) = 1

theorem preserves_iff (L : List ℕ) (hL : ∀ i ∈ L, 0 < i) (hk : 0 < k) :
    Preserves L k ↔ tau (prependMany L ![k]) = 1 / Real.sqrt (L.prod : ℝ) := by
  obtain ⟨_,he⟩ := sharp L hL (unary_pos hk) zero_lt_one (unary_bound hk)
  rw [mul_one] at he
  rw [he]
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨fun i => unary (f i), fun x hx => ?_⟩
    rw [unary_value]
    have hs := spectral_le_frob ![k] (unary_pos hk) (unary (value (shape L) f x))
    have hw := (unary_sq _).trans (hf x hx)
    rw [hw,Real.sqrt_one] at hs
    exact ⟨hs,hw⟩
  · rintro ⟨A,hA⟩
    choose f h using fun i => exists_unary (A i)
    have he' : A = fun i => unary (f i) := funext h
    subst A
    refine ⟨f, fun x hx => ?_⟩
    have hh := (hA x hx).2
    rwa [unary_value, unary_sq] at hh

end Reduction

end TensorFrontiers.TR19
