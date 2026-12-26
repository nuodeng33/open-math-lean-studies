module

public import TensorFrontiers.TR10.Cubic.Verify.Index
public import TensorFrontiers.TR10.Cubic.Normalize.Panels

/-! The rational normal curve has no dependence on three or fewer columns. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Verify

open Normalize
open Upper.Check (θ)

variable {n m : ℕ} {F : Fin m → Fin 4 → Fin n}
  {p : Fin m → Fin n → ℂ} {c : Fin m → ℂ}

def site (i : Fin n) : ℂ := i.val

theorem sites {i j : Fin n} (h : i ≠ j) : site i ≠ site j := by
  unfold site
  exact_mod_cast (show i.val ≠ j.val from fun e => h (Fin.ext e))

theorem triple {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Upper.vol (θ i) (θ j) (θ k) ≠ 0 := by
  unfold θ
  rw [Upper.curve_det]
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (sites hij.symm))
    (sub_ne_zero.mpr (sites hik.symm))) (sub_ne_zero.mpr (sites hjk.symm))

theorem minor_ne_zero {T : Fin 4 → Fin n} (ht : Function.Injective T) (i : Fin 4) :
    Upper.minors θ T i ≠ 0 := by
  fin_cases i <;> simp [Upper.minors] <;> apply triple <;> exact ht.ne (by decide)

def column (F : Fin m → Fin 4 → Fin n) (u : Fin m) (i : Fin n) : ℂ :=
  if h : ∃ j, F u j = i then Upper.minors θ (F u) h.choose else 0

def weight (F : Fin m → Fin 4 → Fin n) (u : Fin m) : ℂ :=
  (∏ i, Upper.minors θ (F u) i)⁻¹

theorem circuits (hd : ∀ u, distinct F u) :
    Upper.Circuits θ F (column F) (weight F) := by
  have hi (u : Fin m) := separate4_sound (Bool.and_eq_true _ _ |>.mp (hd u)).1
  have he (u : Fin m) (j : Fin 4) :
      column F u (F u j) = Upper.minors θ (F u) j := by
    have h : ∃ k, F u k = F u j := ⟨j,rfl⟩
    unfold column
    rw [dite_eq_left h, hi u h.choose_spec]
  refine ⟨hi, ?_, he, ?_⟩
  · intro u v h
    exact dite_eq_right h
  intro u
  simp only [he,weight]
  exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.mpr fun j _ => minor_ne_zero (hi u) j)

theorem on_three (K : Finset (Fin n)) (hk : K.card = 3) (x : Fin n → ℂ) :
    ∃ y : Upper.Vec, ∀ i ∈ K, Upper.eval y (θ i) = x i := by
  obtain ⟨a,b,c',hab,hac,hbc,rfl⟩ := Finset.card_eq_three.mp hk
  let d (i j k : Fin n) := Upper.lag (site i) (site j) (site k)
  have h (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) :
      Upper.eval (d i j k) (θ i) = 1 :=
    (Upper.lag_eval _ _ _ _).trans (inv_mul_cancel₀ (mul_ne_zero
      (sub_ne_zero.mpr (sites hij)) (sub_ne_zero.mpr (sites hik))))
  have l (i j k : Fin n) : Upper.eval (d i j k) (θ j) = 0 := by
    change Upper.eval (Upper.lag _ (site j) _) (Upper.curve (site j)) = 0
    rw [Upper.lag_eval, sub_self, zero_mul,mul_zero]
  have r (i j k : Fin n) : Upper.eval (d i j k) (θ k) = 0 := by
    change Upper.eval (Upper.lag _ _ (site k)) (Upper.curve (site k)) = 0
    rw [Upper.lag_eval, sub_self, mul_zero,mul_zero]
  refine ⟨x a • d a b c' + x b • d b c' a + x c' • d c' a b, fun i hi => ?_⟩
  have H (A B C : Upper.Vec) :
      Upper.eval (x a • A + x b • B + x c' • C) (θ i) =
        x a * Upper.eval A (θ i) + x b * Upper.eval B (θ i) + x c' * Upper.eval C (θ i) := by
    simp [Upper.eval,add_mul, Finset.sum_add_distrib,mul_assoc,Finset.mul_sum]
  rw [H]
  simp only [mem_insert, mem_singleton] at hi
  rcases hi with rfl|rfl|rfl <;>
    simp [l,r,h _ _ _ hab hac,h _ _ _ hbc hab.symm,h _ _ _ hac.symm hbc.symm]

def space (n : ℕ) : Submodule ℂ (Fin n → ℂ) where
  carrier := {v | ∀ x : Upper.Vec, (∑ i, v i * Upper.eval x (θ i)) = 0}
  zero_mem' := fun x => by simp
  add_mem' := fun {v w} hv hw x => by
    simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib,hv x,hw x,zero_add]
  smul_mem' := fun a v hv x => by
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum,hv x,mul_zero]

theorem minimum (hn : 3 ≤ n) (v : Fin n → ℂ) (hv : v ∈ space n) (hnz : v ≠ 0) :
    4 ≤ (supp v).card := by
  by_contra! h
  obtain ⟨K,hsub,_,hk⟩ := Finset.exists_subsuperset_card_eq (subset_univ (supp v))
    (show (supp v).card ≤ 3 by omega) (by simpa using hn)
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hnz
  obtain ⟨y,hy⟩ := on_three K hk (Pi.single j 1)
  have hz : (∑ i, v i * Upper.eval y (θ i)) = 0 := hv y
  rw [Fintype.sum_eq_single j] at hz
  · rw [hy j (hsub (in_supp.mpr hj)),Pi.single_eq_same,mul_one] at hz
    exact hj hz
  intro i hi
  by_cases he : v i = 0
  · simp [he]
  rw [hy i (hsub (in_supp.mpr he)), Pi.single_eq_of_ne hi, mul_zero]

theorem member (hc : Upper.Circuits θ F p c) (u : Fin m) :
    p u ∈ space n := fun x => hc.balanced.eval_zero x u

theorem tetra (hn : 3 ≤ n) (hd : ∀ u, distinct F u)
    (hc : Upper.Circuits θ F p c)
    (hbound : ∀ J, clique p J → J.card ≤ 4)
    (hfill : ∀ J, clique p J → J.card = 4 → ∃ t, supp (p t) = J) :
    Tetra p (space n) :=
  ⟨four hc,different hc hd,member hc,minimum hn,hbound,hfill⟩

theorem fullKernel (hc : Upper.Circuits θ F p c) (ht : Tetra p (space n))
    (hr : Region p univ univ) : Upper.FullKernel θ p := by
  obtain ⟨K,hk,_,hprop⟩ := hr.seed ht
  intro x hx
  obtain ⟨y,hy⟩ := on_three K hk x
  refine ⟨y,fun i => ?_⟩
  let z := fun j : Fin n => Upper.eval y (θ j)
  have he (u : Fin m) (_ : u ∈ univ) : p u ⬝ᵥ (x-z) = 0 := by
    rw [dotProduct_sub, hx u, show p u ⬝ᵥ z = 0 from hc.balanced.eval_zero y u,sub_self]
  have h0 (j : Fin n) (hj : j ∈ K) : (x-z) j = 0 :=
    sub_eq_zero.mpr (hy _ hj).symm
  exact sub_eq_zero.mp (hprop _ he h0 i (mem_univ _))

end TensorFrontiers.TR10.Cubic.Verify
