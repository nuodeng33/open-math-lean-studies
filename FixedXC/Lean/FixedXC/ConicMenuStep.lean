module

public import PolygonXC.Strategies
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max

/-! One pivot for the entire positive cone of a subspace.
A maximal subtraction may have size zero. Even then its residual lies in a
strictly smaller subspace, so there is no need to enumerate supports. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC.Conic

open PolygonXC.Dictionary Module

variable {n w : ℕ} {V : Submodule ℝ (Fin n → ℝ)} {u x : Fin n → ℝ}

def Box (x : Fin n → ℝ) : Prop := ∀ i, 0 ≤ x i ∧ x i ≤ 1

def Inside (V : Submodule ℝ (Fin n → ℝ)) (D : Dict n w) : Prop :=
  ∀ j, (fun i ↦ (D i j).val) ∈ V

def Reaches (D : Dict n w) (x : Fin n → ℝ) : Prop :=
  ∃ a : Coef w, (∀ k, (a k).val ≤ 1) ∧ readout D a = x

def zeroDict (n w : ℕ) : Dict n w := fun _ _ ↦ ⟨0, le_rfl, zero_le_one⟩

theorem inside_zero (V : Submodule ℝ (Fin n → ℝ)) (w : ℕ) : Inside V (zeroDict n w) :=
  fun _ ↦ V.zero_mem

theorem reaches_zero (D : Dict n w) : Reaches D 0 := by
  refine ⟨fun _ ↦ ⟨0, by constructor <;> norm_num⟩, fun _ ↦ zero_le_one, ?_⟩
  ext i
  simp [readout]

/-- Normalize one nonzero feasible point for the entire subspace. -/
theorem pivot (hx : x ∈ V) (hb : Box x) (hne : x ≠ 0) :
    ∃ u ∈ V, Box u ∧ ∃ i, u i = 1 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image x ⟨j, Finset.mem_univ _⟩
  have hp : 0 < x i := ((hb j).1.lt_of_ne hj.symm).trans_le (hi j (Finset.mem_univ _))
  refine ⟨(x i)⁻¹ • x, V.smul_mem _ hx, fun k ↦ ?_, i, inv_mul_cancel₀ hp.ne'⟩
  change 0 ≤ (x i)⁻¹ * x k ∧ (x i)⁻¹ * x k ≤ 1
  exact ⟨mul_nonneg (inv_nonneg.mpr hp.le) (hb k).1,
    (inv_mul_le_iff₀ hp).mpr (by rw [mul_one]; exact hi _ (Finset.mem_univ _))⟩

def slice (V : Submodule ℝ (Fin n → ℝ)) (i : Fin n) :=
  V ⊓ (LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ).ker

theorem slice_lt (hu : u ∈ V) {i : Fin n} (hi : 0 < u i) : slice V i < V := by
  refine lt_of_le_of_ne inf_le_left fun he ↦ ?_
  have hm : u ∈ slice V i := he.symm ▸ hu
  exact hi.ne' (LinearMap.mem_ker.mp (Submodule.mem_inf.mp hm).2)

/-- A single normalized pivot suffices for every input. The coordinate
at which the minimum ratio occurs determines the next subspace. -/
theorem subtract (hu : u ∈ V) (hb : Box u) (ht : ∃ i, u i = 1)
    (hx : x ∈ V) (hbx : Box x) :
    ∃ (i : Fin n) (a : ℝ), 0 < u i ∧ (0 ≤ a ∧ a ≤ 1) ∧
      x - a • u ∈ slice V i ∧ Box (x - a • u) := by
  obtain ⟨j, hj⟩ := ht
  let S := Finset.univ.filter (fun k ↦ 0 < u k)
  have hS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.symm ▸ zero_lt_one⟩
  obtain ⟨i, hi, hm⟩ := S.exists_min_image (fun k ↦ x k / u k) ⟨j,hS⟩
  have hp := (Finset.mem_filter.mp hi).2
  let a := x i / u i
  have ha : 0 ≤ a := div_nonneg (hbx i).1 hp.le
  have ha' : a ≤ 1 := (hm j hS).trans (by rw [hj, div_one]; exact (hbx j).2)
  refine ⟨i, a, hp, ⟨ha, ha'⟩, Submodule.mem_inf.mpr
    ⟨V.sub_mem hx (V.smul_mem _ hu), LinearMap.mem_ker.mpr ?_⟩, fun k ↦ ?_⟩
  · change x i - x i / u i * u i = 0
    rw [div_mul_cancel₀ _ hp.ne', sub_self]
  · have hle : a * u k ≤ x k := by
      rcases (hb k).1.eq_or_lt with h | h
      · rw [← h, mul_zero]
        exact (hbx k).1
      · exact (le_div_iff₀ h).mp (hm k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    exact ⟨sub_nonneg.mpr hle, (sub_le_self (x k) (mul_nonneg ha (hb k).1)).trans (hbx k).2⟩

def addPivot (u : Fin n → ℝ) (hb : Box u) (D : Dict n w) : Dict n (w+1) :=
  fun i ↦ Fin.cons ⟨u i, hb i⟩ (D i)

theorem inside_addPivot (hu : u ∈ V) (hb : Box u) {D : Dict n w}
    (hD : Inside V D) : Inside V (addPivot u hb D) := by
  intro j
  cases j using Fin.cases with
  | zero => exact hu
  | succ j => simpa only [addPivot, Fin.cons_succ] using hD j

theorem reaches_addPivot (hb : Box u) {a : ℝ} (ha : 0 ≤ a ∧ a ≤ 1)
    {D : Dict n w} (hD : Reaches D (x - a • u)) : Reaches (addPivot u hb D) x := by
  obtain ⟨c, hc, he⟩ := hD
  let t : Set.Icc (0 : ℝ) 2 := ⟨a, ha.1, ha.2.trans (by norm_num)⟩
  refine ⟨Fin.cons t c, ?_, ?_⟩
  · intro j
    cases j using Fin.cases with
    | zero => exact ha.2
    | succ j => simpa only [Fin.cons_succ] using hc j
  · ext i
    unfold readout
    rw [Fin.sum_univ_succ]
    simp only [addPivot, Fin.cons_zero, Fin.cons_succ, t]
    have h : (∑ k, (D i k).val * (c k).val) = x i - a * u i := congrFun he i
    rw [h]
    ring

end FixedXC.Conic
