module

public import RA18.ExcessTilt
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! The exact second-order constraint on the contact weights. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Excess
open Matrix Finset Filter Topology Universal
open scoped Classical
variable {ι : Type} [Fintype ι] {r : ℕ}
    {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ}


variable {T : Finset (Finset ι)}

namespace Chart
variable (P : Chart T A w)

def price (J : T) (i : ι) := w i * P.F J i ^ 2
def value (J : T) (i : ι) := (1-w i) * P.F J i ^ 2

def coeff (J : T) (y : ↥T → ℝ) (s : ℝ) (i : ι) :=
  (P.price J i * P.value J i + P.C J i ^ 2 * (sq y - 2*y J + s*y J ^ 2)) /
      P.den J s i

theorem row_expand (J : T) (y : ↥T → ℝ) (s : ℝ) (hs : 0 < s) (i : ι) :
    P.row J y s i = w i + s * (P.C J i ^ 2 - P.price J i) +
      s ^ 2 * P.coeff J y s i := by
  have he : 0 < 1 + s * P.F J i ^ 2 := by positivity
  unfold row price coeff value den
  unfold price
  field_simp
  by_cases h : i ∈ J.val
  · rw [P.inside J i h]
    ring
  rw [P.support J i h]
  ring

theorem nonneg_coeff (hm : Few T A w) (hc : T.card ≤ Fintype.card ι)
    (hn : P.Unit) (J : T) (a : ι → ℝ) :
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
  filter_upwards [small_positive,P.tilt_bound hm hc hn J a] with s hs h
  have he : (∑ i, P.C J i ^ 2) = ∑ i, P.price J i := P.energy J
  simp_rw [P.row_expand J _ s hs] at h
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_sub_distrib,he,
    sub_self,mul_zero,add_zero] at h
  apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos hs)
  linarith only [h]


theorem bound (hm : Few T A w) (hc : T.card ≤ Fintype.card ι)
    (hn : P.Unit) (J : T) (a : ι → ℝ) :
    let y := P.B *ᵥ a
    0 ≤ ∑ i, P.price J i * (P.value J i - (2 * y J - sq y)) := by
  intro y
  have h := P.nonneg_coeff hm hc hn J a
  have he : (∑ i, P.C J i ^ 2) = ∑ i, P.price J i := P.energy J
  simp only [coeff,den,zero_mul,add_zero,div_one, sum_add_distrib, ← sum_mul,he] at h
  simp only [mul_sub (P.price J _) ,sum_sub_distrib,← sum_mul]
  change 0 ≤ _ + (∑ i, P.price J i) * (sq y - 2*y J) at h
  linarith only [h]

end Chart

end RA18.Weight.Excess
