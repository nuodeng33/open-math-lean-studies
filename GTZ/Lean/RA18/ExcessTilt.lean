module

public import RA18.ExcessEnergy
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! Increasing the mass of a single test while moving the data. -/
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

def tilt (J : T) (s : ℝ) (S : T) := (1:ℝ) + if S = J then s else 0
def den (J : T) (s : ℝ) (i : ι) := 1 + s * P.F J i ^ 2
def row (J : T) (y : ↥T → ℝ) (s : ℝ) (i : ι) :=
  (w i + s * P.C J i ^ 2 * (1 + s * (sq y - 2 * y J + s * y J ^ 2))) / P.den J s i

theorem den_eq (hn : P.Unit) (J : T) (s : ℝ) :
    P.den J s = P.Mᵀ *ᵥ tilt J s := by
  ext i
  simp only [M,mulVec,dotProduct,transpose_apply,of_apply,den,tilt,mul_add,mul_one,
    sum_add_distrib,hn i,mul_ite,mul_zero,sum_ite_eq',mem_univ,↓reduceIte]
  ring

omit [Fintype ι] in
theorem tilt_sum (J : T) (s : ℝ) (f : ↥T → ℝ) :
    (∑ S, tilt J s S * f S) = (∑ S, f S) + s * f J := by
  simp [tilt,add_mul,sum_add_distrib,ite_mul]

theorem tilt_row (hm : Few T A w) (hc : T.card ≤ Fintype.card ι)
    (hn : P.Unit) (J : T) (a : ι → ℝ) (s : ℝ) (i : ι) :
    let y := P.B *ᵥ a
    (∑ S, tilt J s S * ((P.C S i - y S * (s * P.C J i)) ^ 2 / P.den J s i)) =
      P.row J y s i := by
  intro y
  have he : ∑ S, P.C S i * y S = 0 := congrFun (P.orth_rows hm hc hn a) i
  simp only [← mul_div_assoc,← sum_div]
  rw [tilt_sum]
  have h (S) : (P.C S i - y S * (s * P.C J i)) ^ 2 =
      P.C S i ^ 2 - 2 * s * P.C J i * (P.C S i * y S) +
        (s * P.C J i) ^ 2 * y S ^ 2 := by ring
  simp_rw [h]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,he,P.mass_c hm hc hn]
  unfold row sq
  ring

theorem tilt_bound (hm : Few T A w) (hc : T.card ≤ Fintype.card ι)
    (hn : P.Unit) (J : T) (a : ι → ℝ) :
    ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), (∑ i, w i) ≤ ∑ i, P.row J (P.B *ᵥ a) s i := by
  have hu : Tendsto (fun s : ℝ => s • P.C J) (𝓝 0) (𝓝 0) := by
    simpa only [zero_smul] using! (tendsto_id.smul (tendsto_const_nhds (x := P.C J)) :
      Tendsto (fun s : ℝ => s • P.C J) (𝓝 0) (𝓝 ((0:ℝ) • P.C J)))
  have hd : Tendsto (P.den J) (𝓝 0) (𝓝 1) := by
    have hh : Continuous (P.den J) := by unfold den; fun_prop
    simpa only [show P.den J 0 = 1 by ext; simp [den]] using hh.tendsto 0
  filter_upwards [P.variation hm hc a hu hd
    (Eventually.of_forall (P.den_eq hn J))] with s he
  refine he.trans_eq ?_
  simp only [charge,mul_sum,Pi.smul_apply,smul_eq_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => P.tilt_row hm hc hn J a s i

end Chart

end RA18.Weight.Excess
