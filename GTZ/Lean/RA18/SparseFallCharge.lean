module

public import RA18.SparseDecodeNear
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! A simultaneous price bound under the row and column motions of the contact family. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Excess.Chart
open Matrix Finset Filter Topology Universal
open scoped Classical
variable {ι : Type} [Fintype ι] {r : ℕ}
    {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ} {T : Finset (Finset ι)} {P : Chart T A w}


/-- This local lower bound on simultaneous recovery concerns only the
matrix argument. No optimization over the labels is imposed. -/
structure Barrier (P : Chart T A w) : Prop where
  hn : P.Unit
  pos : ∀ i, 0 < w i
  budget : Zone r w
  small : ∑ i, w i ≤ 1
  hold : ∀ᶠ U in 𝓝 (scaled A w), ∀ b : ℝ,
    (∀ v, Decoder.Feasible U T v → (∑ i, v i) ≤ b) → (∑ i, w i) ≤ b

theorem allowance (a u d v : ι → ℝ) (hd : ∀ i, 0 < d i)
    (hv : Decoder.Feasible (scaled (bend (scaled A w) a u) d) T v)
    (S : T) :
    (∑ i, (v i / d i) * P.F S i ^ 2) ≤ P.charge a u d S := by
  let f := fun i => P.F S i / Real.sqrt (d i)
  let c := fun i => (P.C S i - (P.B *ᵥ a) S * u i) / Real.sqrt (d i)
  have hf (i : ι) (h : i ∉ S.val) : f i = 0 := by simp [f,P.support S i h]
  have ho (x : Fin r → ℝ) : ∑ i, (f i - c i) *
      (scaled (bend (scaled A w) a u) d *ᵥ x) i = 0 := by
    refine Eq.trans ?_ (P.orth_bend a u S x)
    refine sum_congr rfl fun i _ => ?_
    rw [scaled_apply]
    change (P.F S i / _ - (P.C S i - _ * u i) / _) * _ =
      (P.F S i - P.C S i + _ * u i) * _
    have h := Real.sqrt_pos.mpr (hd i)
    field_simp
    ring
  refine le_trans (le_of_eq ?_) ((hv S.val S.property f c hf ho).trans_eq ?_)
  · refine sum_congr rfl fun i _ => ?_
    unfold f
    rw [div_pow,Real.sq_sqrt (hd i).le]
    ring
  exact sum_congr rfl fun i _ => by simp only [c,div_pow,Real.sq_sqrt (hd i).le]

theorem charges (a u d v : ι → ℝ) (hd : ∀ i, 0 < d i)
    (hv : Decoder.Feasible (scaled (bend (scaled A w) a u) d) T v)
    (l : ↥T → ℝ) (hl : ∀ S, 0 ≤ l S) (he : d = P.Mᵀ *ᵥ l) :
    (∑ i, v i) ≤ ∑ S, l S * P.charge a u d S := by
  have h := sum_le_sum (s := univ) fun S _ =>
    mul_le_mul_of_nonneg_left (P.allowance a u d v hd hv S) (hl S)
  refine (le_of_eq ?_).trans h
  simp only [mul_sum]
  rw [sum_comm (s := univ) (t := (univ : Finset ι))]
  refine sum_congr rfl fun i _ => ?_
  calc
    v i = (v i/d i)*d i := (div_mul_cancel₀ _ (hd i).ne').symm
    _ = (v i/d i) * ∑ S, P.F S i ^ 2 * l S := by
      exact congrArg (fun z : ℝ => (v i/d i)*z) (congrFun he i)
    _ = _ := by rw [mul_sum];exact sum_congr rfl fun _ _ => by ring

namespace Barrier
variable (h : P.Barrier)
include h

theorem variation (a : ι → ℝ) {u d : ℝ → ι → ℝ}
    (hu : Tendsto u (𝓝 0) (𝓝 0)) (hd : Tendsto d (𝓝 0) (𝓝 1))
    (l : ℝ → ↥T → ℝ) (hl : ∀ s : ℝ, 0 < s → ∀ S, 0 ≤ l s S)
    (he : ∀ s : ℝ, d s = P.Mᵀ *ᵥ l s) :
    ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), (∑ i, w i) ≤ ∑ S, l s S * P.charge a (u s) (d s) S := by
  have hh : ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), ∀ i, 0 < d s i := by
    rw [Filter.eventually_all]
    intro i
    exact ((tendsto_pi_nhds.mp hd i).mono_left nhdsWithin_le_nhds).eventually
      (lt_mem_nhds (by simp))
  have hk := (bend_limit (scaled A w) a hu hd).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  filter_upwards [hh,hk.eventually h.hold,small_positive] with s hs hq hp
  exact hq _ fun v hv => P.charges a _ _ v hs hv (l s) (hl s hp) (he s)

end Barrier
end RA18.Weight.Excess.Chart
