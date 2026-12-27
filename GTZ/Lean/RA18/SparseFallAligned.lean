module

public import RA18.SparseFallTilt
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! Equality of the normalized readings on shared supports. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Excess.Chart
open Matrix Finset Filter Topology Universal
open scoped Classical
variable {ι : Type} [Fintype ι] {r : ℕ}
    {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ} {T : Finset (Finset ι)} {P : Chart T A w}

namespace Barrier
variable (hyp : P.Barrier)
include hyp

theorem attained (J : T) (i : ι) : P.score J (P.sample J i) = P.value J i := by
  simp only [score,sq,P.sample_apply,mul_pow,← sum_mul,hyp.mass_b,value]
  by_cases h : P.F J i = 0
  · simp [h]
  rw [P.bon J i h]
  ring

theorem price_pos (J : T) {i : ι} (h : P.F J i ≠ 0) :
    0 < P.price J i := mul_pos (hyp.pos i) (sq_pos_of_ne_zero h)

theorem propagate (J : T) (a : ι → ℝ)
    (he : ∀ j, P.value J j ≤ P.score J a) {i : ι} (h : P.F J i ≠ 0) :
    P.score J a = P.value J i := by
  have hs (j) : P.price J j * (P.value J j - P.score J a) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hyp.pos j).le (sq_nonneg _)) (sub_nonpos.mpr (he j))
  have hh : 0 ≤ ∑ j, P.price J j * (P.value J j - P.score J a) := hyp.bound J a
  have hz := (sum_eq_zero_iff_of_nonpos (fun j _ => hs j)).mp
    (le_antisymm (sum_nonpos (fun j _ => hs j)) hh) _ (mem_univ i)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (hyp.price_pos J h).ne')).symm

theorem highest (J : T) {i : ι} (h : P.F J i ≠ 0) (a : ι → ℝ) :
    P.score J a ≤ P.value J i := by
  obtain ⟨j,_,hj⟩ := exists_max_image univ (P.value J) ⟨i,mem_univ i⟩
  have he (k) : P.value J k ≤ P.score J (P.sample J j) := by
    rw [hyp.attained J j]
    exact hj k (mem_univ _)
  have hi := hyp.propagate J _ he h
  by_contra! hf
  have hh (k) := (he k).trans (hi.le.trans hf.le)
  exact hf.ne' (hyp.propagate J a hh h)

theorem aligned : P.Aligned := by
  intro J i j hi hj S
  let a := P.sample J i
  let b := P.sample J j
  have h (k) (hk : P.F J k ≠ 0) : P.score J ((1/2:ℝ) • (a+b)) ≤
      P.score J (P.sample J k) := by
    rw [hyp.attained J k]
    exact hyp.highest J hk _
  have hf : sq (P.B *ᵥ a - P.B *ᵥ b) ≤ 0 := by
    have h₁ : P.score J ((1/2:ℝ) • (a+b)) ≤ P.score J a := h i hi
    have h₂ : P.score J ((1/2:ℝ) • (a+b)) ≤ P.score J b := h j hj
    linarith only [P.average J a b,h₁,h₂]
  have he := congrFun (sub_eq_zero.mp ((sq_zero_iff _).mp
    (le_antisymm hf (sq_nonnegative _)))) S
  exact (P.sample_apply J i S).symm.trans (he.trans (P.sample_apply J j S))
end Barrier
end RA18.Weight.Excess.Chart
