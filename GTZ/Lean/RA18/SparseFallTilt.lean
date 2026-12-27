module

public import RA18.SparseFallOrth
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! Column tilts for a simultaneous recovery bound, with no assumption on how many tests are active. -/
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

theorem tilt_row (J : T) (a : ι → ℝ) (s : ℝ) (i : ι) :
    let y := P.B *ᵥ a
    (∑ S, tilt J s S * ((P.C S i - y S * (s * P.C J i)) ^ 2 / P.den J s i)) =
      P.row J y s i := by
  intro y
  have he : ∑ S, P.C S i * y S = 0 := congrFun (hyp.orth_rows a) i
  simp only [← mul_div_assoc,← sum_div]
  rw [tilt_sum]
  have h (S) : (P.C S i - y S * (s * P.C J i)) ^ 2 =
      P.C S i ^ 2 - 2 * s * P.C J i * (P.C S i * y S) +
        (s * P.C J i) ^ 2 * y S ^ 2 := by ring
  simp_rw [h]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,he,hyp.mass_c]
  unfold row sq
  ring

theorem tilt_bound (J : T) (a : ι → ℝ) :
    ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), (∑ i, w i) ≤ ∑ i, P.row J (P.B *ᵥ a) s i := by
  have hu : Tendsto (fun s : ℝ => s • P.C J) (𝓝 0) (𝓝 0) := by
    simpa only [zero_smul] using! (tendsto_id.smul (tendsto_const_nhds (x := P.C J)) :
      Tendsto (fun s : ℝ => s • P.C J) (𝓝 0) (𝓝 ((0:ℝ) • P.C J)))
  have hd : Tendsto (P.den J) (𝓝 0) (𝓝 1) := by
    have hh : Continuous (P.den J) := by unfold den; fun_prop
    simpa only [show P.den J 0 = 1 by ext; simp [den]] using hh.tendsto 0
  filter_upwards [hyp.variation a hu hd
    (tilt J) (by intro s hs S;unfold tilt;split <;> positivity) (P.den_eq hyp.hn J)] with s he
  refine he.trans_eq ?_
  simp only [charge,mul_sum,Pi.smul_apply,smul_eq_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => hyp.tilt_row J a s i

theorem nonneg_coeff (J : T) (a : ι → ℝ) :
    0 ≤ ∑ i, P.coeff J (P.B *ᵥ a) 0 i := by
  let y := P.B *ᵥ a
  have hl : ContinuousAt (fun s => ∑ i, P.coeff J y s i) 0 := by
    refine tendsto_finsetSum _ ?_
    intro i _
    have hf : ContinuousAt (fun s => P.coeff J y s i) 0 := by
      unfold coeff den
      fun_prop (disch := norm_num)
    exact hf
  have hg := hl.continuousWithinAt (s := Set.Ioi (0:ℝ))
  refine ge_of_tendsto hg.tendsto ?_
  filter_upwards [small_positive,hyp.tilt_bound J a] with s hs h
  have he : (∑ i, P.C J i ^ 2) = ∑ i, P.price J i := P.energy J
  simp_rw [P.row_expand J _ s hs] at h
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_sub_distrib,he,
    sub_self,mul_zero,add_zero] at h
  apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos hs)
  linarith only [h]


theorem bound (J : T) (a : ι → ℝ) :
    let y := P.B *ᵥ a
    0 ≤ ∑ i, P.price J i * (P.value J i - (2 * y J - sq y)) := by
  intro y
  have h := hyp.nonneg_coeff J a
  have he : (∑ i, P.C J i ^ 2) = ∑ i, P.price J i := P.energy J
  simp only [coeff,den,zero_mul,add_zero,div_one, sum_add_distrib, ← sum_mul,he] at h
  simp only [mul_sub (P.price J _) ,sum_sub_distrib,← sum_mul]
  change 0 ≤ _ + (∑ i, P.price J i) * (sq y - 2*y J) at h
  linarith only [h]
end Barrier
end RA18.Weight.Excess.Chart
