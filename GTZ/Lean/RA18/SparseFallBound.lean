module

public import RA18.SparseFallColumns
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! A common positive threshold for the simultaneous recovery problem has a decreasing perturbation. -/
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
include hr ha

theorem sole {J : T} {i j : ι} (hi : P.F J i ≠ 0) (hj : P.F J j ≠ 0) : i = j := by
  by_contra h
  have hx : (∑ k ∈ ({i,j} : Finset ι), w k * P.F J k ^ 2) ≤ w i * P.F J i ^ 2 := by
    have hh := hyp.projected_bound hr ha hi
    rw [P.energy J] at hh
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun k _ _ =>
      mul_nonneg (hyp.pos k).le (sq_nonneg _))).trans hh
  rw [sum_pair h] at hx
  exact (not_le.mpr (lt_add_of_pos_right _ (mul_pos (hyp.pos j) (sq_pos_of_ne_zero hj)))) hx

theorem impossible : False := by
  obtain ⟨G,hg,hp⟩ := P.projection ha hyp.pos
  have hd (i : ι) : G i i = w i := by
    obtain ⟨S,hi⟩ : ∃ S, P.F S i ≠ 0 := by
      by_contra! hh
      have h := hyp.hn i
      simp [hh] at h
    have hk := congrFun (hp S) i
    change ∑ k, G i k * P.F S k = P.C S i at hk
    have hs : i ∈ S.val := Classical.byContradiction fun h => hi (P.support S i h)
    rw [sum_eq_single i,P.inside S i hs] at hk
    · exact mul_right_cancel₀ hi hk
    · intro j _ hj
      rw [show P.F S j = 0 from Classical.byContradiction fun h =>
        hj (hyp.sole hr ha h hi),mul_zero]
    · simp
  have ht : G.trace = ∑ i, w i := sum_congr rfl fun i _ => hd i
  exact hyp.budget.1.ne (ht.symm.trans hg)

end Barrier

/-- The perturbed data remain full rank. Every price vector meeting all
of the listed tests at these data has strictly lower total price. -/
theorem fall (P : Chart T A w) (hn : P.Unit) (ha : Function.Injective A.mulVec)
    (hw : ∀ i, 0 < w i) (hz : Zone r w) (hs : ∑ i, w i ≤ 1)
    (hr : ∀ R : T, R.val.card = r)
    {O : Set (Matrix ι (Fin r) ℝ)} (hO : O ∈ 𝓝 (scaled A w)) :
    ∃ U ∈ O, Function.Injective U.mulVec ∧ ∃ b : ℝ, b < ∑ i, w i ∧
       ∀ v, Decoder.Feasible U T v → (∑ i, v i) ≤ b := by
  by_contra h
  have hb : P.Barrier := by
    refine ⟨hn,hw,hz,hs,?_⟩
    have hf : ContinuousAt (fun U => (U,w)) (scaled A w) := (continuous_id.prodMk (continuous_const (y := w)) :
      Continuous (fun u : Matrix ι (Fin r) ℝ => (u,w))).continuousAt
    filter_upwards [hO,hf.eventually (regular (scaled_full ha hw) hw)] with U hu h'
    exact fun b hb => le_of_not_gt (fun ht => h ⟨U,hu,h'.1,b,ht,hb⟩)
  exact hb.impossible hr ha

end RA18.Weight.Excess.Chart
