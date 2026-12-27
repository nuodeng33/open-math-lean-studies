module

public import RA18.ExcessLimit
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! Unweighted variations force orthogonality on the contact side as well as the label side. -/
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

def Unit : Prop := ∀ i, ∑ S, P.F S i ^ 2 = 1

theorem unit_weights (hn : P.Unit) : P.Mᵀ *ᵥ (1 : ↥T → ℝ) = 1 := by
  ext i
  simp only [M,mulVec,dotProduct,transpose_apply,of_apply,Pi.one_apply,mul_one,hn i]

theorem sum_charge (hn : P.Unit) : (∑ S, sq (P.C S)) = ∑ i, w i := by
  simp_rw [P.energy]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by rw [← mul_sum,hn i,mul_one]

theorem charge_unif (hn : P.Unit) (a : ι → ℝ) (s : ℝ) :
    let y := P.B *ᵥ a
    let h := P.Cᵀ *ᵥ y
    (∑ S, (1:ℝ) * P.charge a (s • h) 1 S) =
      (∑ i, w i) + (s ^ 2 * sq y - 2*s) * sq h := by
  intro y h
  rw [← P.sum_charge hn]
  simp only [charge,one_mul,Pi.one_apply,div_one,Pi.smul_apply,smul_eq_mul]
  unfold sq
  rw [sum_comm, sum_comm (s := univ) (t := (univ : Finset ι))
    (f := fun (S : T) (i : ι) => P.C S i ^ 2),mul_sum _ _ _,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have he (S : T) : (P.C S i - (P.B *ᵥ a) S * (s * h i)) ^ 2 =
      P.C S i ^ 2 + s^2*h i ^ 2 * y S ^ 2 - 2*s*h i * (P.C S i * y S) := by
    change (P.C S i - y S * (s*h i)) ^ 2 = _
    ring
  simp_rw [he]
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,
    show (∑ S, P.C S i * y S) = h i from rfl]
  ring

theorem orth_rows (hm : Few T A w) (hc : T.card ≤ Fintype.card ι)
    (hn : P.Unit) (a : ι → ℝ) : P.Cᵀ *ᵥ (P.B *ᵥ a) = 0 := by
  let y := P.B *ᵥ a
  let h := P.Cᵀ *ᵥ y
  have hu : Tendsto (fun s : ℝ => s • h) (𝓝 0) (𝓝 0) := by
    simpa only [zero_smul] using! (tendsto_id.smul (tendsto_const_nhds (x := h)) :
      Tendsto (fun s : ℝ => s • h) (𝓝 0) (𝓝 ((0:ℝ) • h)))
  have hh := P.variation hm hc a hu (tendsto_const_nhds (x := (1:ι → ℝ)))
    (l := fun _ => 1) (Eventually.of_forall fun _ => (P.unit_weights hn).symm)
  have hb : ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), s * sq y < 2 :=
    ((continuous_id.mul continuous_const : Continuous fun s : ℝ =>
      s * sq y).continuousAt.continuousWithinAt).eventually (gt_mem_nhds (by simp))
  obtain ⟨s,hs,ht,he⟩ := (small_positive.and (hb.and hh)).exists
  replace he := he.trans_eq (P.charge_unif hn a s)
  by_contra hf
  have hz : 0 < sq h := lt_of_le_of_ne (sq_nonnegative h)
    (Ne.symm (mt (sq_zero_iff h).mp hf))
  have hneg : s^2 * sq y - 2*s < 0 := by
    linarith only [mul_lt_mul_of_pos_left ht hs]
  exact (not_lt.mpr he) (add_lt_of_neg_right _ (mul_neg_of_neg_of_pos hneg hz))

end Chart

end RA18.Weight.Excess
