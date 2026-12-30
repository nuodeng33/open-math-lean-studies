import IsoWeights
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Cast.Lemmas

/-!
The data measured by a pure test, a weighted test, and the change of the
distinguished vector f' to e'. No field-of-definition argument is necessary:
even a complex expansion is constrained by its integral readings.
-/
namespace Iso
open IsoMukai
variable {I R : Type*} [Fintype I] [LinearOrder I]
  [AddCommGroup R] [Module ℤ R]
  (B : R →ₗ[ℤ] R →ₗ[ℤ] ℤ) (s d : ℤ)

open scoped Classical

noncomputable def moving (t : I) : Finset (Matching I) :=
  Finset.univ.filter fun τ => τ.val t ≠ t

noncomputable def fibre (t : I) (σ : Matching I) : Finset (Matching I) :=
  (moving t).filter fun τ => detach t τ = σ

@[simp] theorem mem_moving {t : I} {τ : Matching I} :
    τ ∈ moving t ↔ τ.val t ≠ t := by simp [moving]

@[simp] theorem mem_fibre {t : I} {σ τ : Matching I} :
    τ ∈ fibre t σ ↔ τ.val t ≠ t ∧ detach t τ = σ := by simp [fibre]

variable {K : Type*} [Field K]
  {t : I} {c : Matching I → K} {T : (I → L R) → ℤ}

theorem fibre_read (σ : Matching I) (ht : σ.val t = t) (c : Matching I → K) :
    (∑ τ : Matching I, c τ *
       (((if τ.val t = t then d else 1 : ℤ) * (if detach t τ = σ then 1 else 0) : ℤ) : K)) =
      (d : K) * c σ + ∑ τ ∈ fibre t σ, c τ := by
  let f := fun τ : Matching I => c τ *
    (((if τ.val t = t then d else 1 : ℤ) * (if detach t τ = σ then 1 else 0) : ℤ) : K)
  change ∑ τ, f τ = _
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun τ : Matching I => τ.val t = t)]
  congr 1
  · rw [Finset.sum_eq_single_of_mem σ (by simp [ht])]
    · simp [f, ht, detach_eq t σ ht, mul_comm]
    · intro τ hτ hn
      have h : τ.val t = t := (Finset.mem_filter.mp hτ).2
      simp [f, detach_eq t τ h, hn]
  · change ∑ τ ∈ moving t, f τ = _
    rw [fibre, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro τ h
    by_cases hh : detach t τ = σ <;> simp [f, mem_moving.mp h, hh]

variable [Module.Free ℤ R] [Module.Finite ℤ R] (sym : ∀ x y, B x y = B y x)
    (hu : Function.Surjective B) (hr : Module.finrank ℤ R = 20)
include sym hu hr

theorem integral_pure (e : ∀ x, (T x : K) = ∑ τ, c τ * (diagram B s d τ x : K))
    (σ : Matching I) (hs : (edges σ).card ≤ 10) :
    ∃ z : ℤ, (z : K) = c σ := by
  obtain ⟨x,_,_,hx⟩ := choose_test B s d sym hu hr σ hs
  exact ⟨T x, by simp [e, hx]⟩

theorem integral_weight (e : ∀ x, (T x : K) = ∑ τ, c τ * (starDiagram B s d t τ x : K))
    (σ : Matching I) (hs : (edges σ).card ≤ 10) :
    ∃ z : ℤ, (z : K) = (if σ.val t = t then 1 else (s : K)) * c σ := by
  obtain ⟨x,h,_,hx⟩ := choose_test B s d sym hu hr σ hs
  refine ⟨T x, ?_⟩
  rw [e, Finset.sum_eq_single σ]
  · rw [test_weight B s d t σ sym x h, hx]
    simp [mul_comm]
  · intro τ _ hn
    rw [test_weight B s d t τ sym x h, hx]
    simp [hn]
  · simp

theorem integral_fibre (e : ∀ x, (T x : K) = ∑ τ, c τ * (starDiagram B s d t τ x : K))
    (σ : Matching I) (ht : σ.val t = t) (hs : (edges σ).card ≤ 10) :
    ∃ z : ℤ, (z : K) = ∑ τ ∈ fibre t σ, c τ := by
  obtain ⟨x,h,g,hx⟩ := choose_test B s d sym hu hr σ hs
  obtain ⟨a,ha⟩ := integral_weight B s d sym hu hr e σ hs
  simp only [ite_eq_left ht, one_mul] at ha
  refine ⟨T (Function.update x t (1,0,0)) - d*a, ?_⟩
  rw [Int.cast_sub, Int.cast_mul, ha, e]
  simp_rw [fun τ => test_fibre B s d t τ x h (g t (mem_gaps.mpr ht.symm)), hx]
  rw [fibre_read d σ ht c, add_sub_cancel_left]

end Iso
