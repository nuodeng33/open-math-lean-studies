module

public import TensorFrontiers.TR10.Basic
public import Mathlib.Tactic.Ring

/-! Polarize an arbitrary converging sequence of decomposable cubics. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical

namespace TensorFrontiers.TR10

namespace Polarization

variable {n r : ℕ}

/-- Average over the six permutations of the three factors. -/
def average (T : Tensor 3 n) : Tensor 3 n :=
  fun a => (T a + T (a ∘ Equiv.swap 0 1) + T (a ∘ Equiv.swap 0 2) +
    T (a ∘ Equiv.swap 1 2) + T (a ∘ ((Equiv.swap 0 1).trans (Equiv.swap 1 2))) +
    T (a ∘ ((Equiv.swap 1 2).trans (Equiv.swap 0 1)))) / 6

theorem average_fixed {T : Tensor 3 n} (h : Symmetric T) : average T = T := by
  funext a
  unfold Symmetric at h
  simp only [average,h]
  ring

theorem average_continuous : Continuous (average (n := n)) := by
  apply continuous_pi
  intro i
  unfold average
  fun_prop

def signedSum (A : Fin 3 → Fin n → ℂ) (i : Fin 4) : Fin n → ℂ :=
  ![A 0 + A 1 + A 2, A 0 - A 1 - A 2, -A 0 + A 1 - A 2, -A 0 - A 1 + A 2] i

def enumeration (r : ℕ) : (Fin r × Fin 4) ≃ Fin (4*r) :=
  Fintype.equivFinOfCardEq (by simp [mul_comm])

def decompose (A : Factors 3 n r) : Powers n (4*r) :=
  (fun _ => 1/24, fun j => signedSum (A ((enumeration r).symm j).1)
    ((enumeration r).symm j).2)

theorem average_cp (A : Factors 3 n r) : powers 3 (decompose A) = average (cp A) := by
  funext a
  unfold average powers cp
  rw [← (enumeration r).sum_comp,Fintype.sum_prod_type]
  simp only [← Finset.sum_add_distrib,div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp [decompose,Fin.sum_univ_four,signedSum,Fin.prod_univ_three,
    Equiv.swap_apply_def]
  ring

end Polarization

open Polarization

/-- Every symmetric cubic of ordinary border rank at most r has
symmetric border rank at most 4r, including degenerate approximations. -/
theorem polarize {n r : ℕ} {T : Tensor 3 n} (hs : Symmetric T) (hb : Border T r) :
    SymBorder T (4*r) := by
  obtain ⟨A,hA⟩ := (border_iff _ _).mp hb
  refine (symBorder_iff _ _).mpr ⟨fun i => decompose (A i),?_⟩
  have h := (average_continuous.tendsto _).comp hA
  rw [average_fixed hs] at h
  exact h.congr' (Eventually.of_forall fun i => (average_cp (A i)).symm)

end TensorFrontiers.TR10
