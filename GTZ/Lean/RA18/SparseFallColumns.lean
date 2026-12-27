module

public import RA18.SparseFallLaw
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! Aligned tests with overlapping supports must be proportional, including their projected parts. -/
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

variable (hr : ∀ R : T, R.val.card = r) (ha : Function.Injective A.mulVec)
include hr

theorem proportion {J S : T} {i : ι} (hi : P.F J i ≠ 0) (hs : P.F S i ≠ 0) (k : ι) :
    P.F S k * P.F J i = P.F J k * P.F S i := by
  have h := hyp.aligned
  have he := hyp.same_support hr h ((P.mem_support J i).mpr hi) ((P.mem_support S i).mpr hs)
  by_cases hk : P.F J k = 0
  · have hs' : P.F S k = 0 := by
      by_contra hh
      exact (P.mem_support J k).mp (he.symm ▸ (P.mem_support S k).mpr hh) hk
    rw [hs',hk,zero_mul,zero_mul]
  have hks := (P.mem_support S k).mp (he ▸ (P.mem_support J k).mpr hk)
  have h₁ := h J k i hk hi S
  have h₂ := h J k i hk hi J
  rw [P.bon S k hks,P.bon S i hs] at h₁
  rw [P.bon J k hk,P.bon J i hi] at h₂
  apply mul_left_cancel₀ (mul_ne_zero (sub_pos.mpr (hyp.budget.lt k)).ne' hk)
  linarith only [congrArg (fun z => z * P.F J i) h₁,congrArg (fun z => z * P.F S i) h₂]

include ha

theorem projection_pair {J S : T} {i : ι} (hi : P.F J i ≠ 0) (hs : P.F S i ≠ 0) (k : ι) :
    P.C S k * P.F J i = P.C J k * P.F S i := by
  obtain ⟨G,_,hg⟩ := P.projection ha hyp.pos
  rw [← hg S,← hg J]
  simp only [mulVec,dotProduct,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_assoc,hyp.proportion hr hi hs j,mul_assoc]

theorem rigidity {J : T} {i : ι} (hi : P.F J i ≠ 0) (k : ι) :
    P.C J k = (∑ S, P.C S k * P.C S i) * P.F J i := by
  have he := congrFun (hyp.orth_rows (Pi.single i 1)) k
  rw [mulVec_single_one,Pi.zero_apply] at he
  change ∑ S, P.C S k * (P.F S i - P.C S i) = 0 at he
  simp only [mul_sub,sum_sub_distrib] at he
  rw [← sub_eq_zero.mp he,sum_mul]
  calc
    P.C J k = P.C J k * (∑ S, P.F S i ^ 2) := by rw [hyp.hn i,mul_one]
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun S _ => ?_
      by_cases hs : P.F S i = 0
      · simp [hs]
      rw [pow_two,← mul_assoc,← hyp.projection_pair hr ha hi hs,mul_right_comm]

theorem projected_bound {J : T} {i : ι} (hi : P.F J i ≠ 0) :
    sq (P.C J) ≤ w i * P.F J i ^ 2 := by
  have hb (k : ι) : P.C J k ^ 2 ≤ w k * (w i * P.F J i ^ 2) := by
    have hh := sum_mul_sq_le_sq_mul_sq univ (fun S => P.C S k) (fun S => P.C S i)
    rw [hyp.mass_c,hyp.mass_c] at hh
    rw [hyp.rigidity hr ha hi,mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hh (sq_nonneg _)
  refine (sum_le_sum (fun k _ => hb k)).trans ?_
  rw [← sum_mul]
  exact mul_le_of_le_one_left (mul_nonneg (hyp.pos i).le (sq_nonneg _)) hyp.small

end Barrier
end RA18.Weight.Excess.Chart
