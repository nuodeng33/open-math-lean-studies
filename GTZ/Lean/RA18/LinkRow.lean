module

public import RA18.JointFrame
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FunProp
import Mathlib.Algebra.BigOperators.Option

/-! Global replacement at a minimum. A new row that dominates a
combination of total price greater than one has a strict completion. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight
open Matrix Finset
variable {ι : Type} [Fintype ι] {r s n : ℕ}
    {A : Matrix ι (Fin r) ℝ} {B : Matrix ι (Fin s) ℝ} {w : ι → ℝ}

open Filter Topology
open scoped Classical
namespace Link

def append (A : Matrix ι (Fin r) ℝ) (b : Fin r → ℝ) : Matrix (Option ι) (Fin r) ℝ :=
  Matrix.of fun i => i.elim b A

def pay (w v : ι → ℝ) (t : ℝ) (i : Option ι) : ℝ :=
  i.elim t fun j => w j - t * v j

variable {b : Fin r → ℝ} {v : ι → ℝ} {t : ℝ}

omit [Fintype ι] in
theorem append_full (ha : Function.Injective A.mulVec) (b : Fin r → ℝ) :
    Function.Injective (append A b).mulVec := by
  intro x y he
  exact ha (funext fun i => congrFun he (some i))

theorem pay_pos (hw : ∀ i, 0 < w i) (v : ι → ℝ) :
    ∃ t, 0 < t ∧ ∀ i, 0 < pay w v t i := by
  obtain ⟨t,ht,hp⟩ := (small_positive.and (drift_pos hw (-v))).exists
  refine ⟨t,ht,fun i => ?_⟩
  cases i with
  | none => exact ht
  | some i => simpa [pay,drift,sub_eq_add_neg] using hp i

theorem pay_total (w : ι → ℝ) (hv : 1 < ∑ i, v i) (ht : 0 < t) :
    ∑ i, pay w v t i < ∑ i, w i := by
  rw [Fintype.sum_option]
  change t + ∑ i, (w i - t * v i) < _
  rw [sum_sub_distrib,← mul_sum]
  linarith only [mul_lt_mul_of_pos_left hv ht]

theorem pay_cost (A : Matrix ι (Fin r) ℝ) (b : Fin r → ℝ) (w v : ι → ℝ) (t : ℝ)
    (x : Fin r → ℝ) :
    cost (append A b) (pay w v t) x = cost A w x + t * ((b ⬝ᵥ x)^2 - cost A v x) := by
  unfold cost
  rw [Fintype.sum_option]
  change t * (b ⬝ᵥ x)^2 + ∑ i, (w i - t * v i) * ((A *ᵥ x) i)^2 = _
  simp only [sub_mul,mul_assoc,sum_sub_distrib,← mul_sum]
  ring

def Completes (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ) (b : Fin r → ℝ) :=
  ∃ T : Finset ι, T.card + 1 = r ∧ ∀ x, x ≠ 0 → 0 < gap A w T x + (b ⬝ᵥ x)^2

theorem append_lost (ho : Obstructed A w) (hb : ¬ Completes A w b)
    (v : ι → ℝ) (hv : ∀ x, cost A v x ≤ (b ⬝ᵥ x)^2) (ht : 0 < t) :
    Obstructed (append A b) (pay w v t) := by
  intro S hS
  have hcost (x) : cost A w x ≤ cost (append A b) (pay w v t) x := by
    rw [pay_cost]
    exact le_add_of_nonneg_right (mul_nonneg ht.le (sub_nonneg.mpr (hv x)))
  have hs (x : Fin r → ℝ) :
      (∑ i ∈ S.erase none, ((append A b *ᵥ x) i)^2) =
      ∑ i ∈ eraseNone S, ((A *ᵥ x) i)^2 := by
    rw [← map_some_eraseNone,sum_map]
    rfl
  by_cases hn : none ∈ S
  · have hc : (eraseNone S).card + 1 = r := by
      rw [card_eraseNone_eq_card_erase,card_erase_add_one hn,hS]
    unfold Completes at hb
    push Not at hb
    obtain ⟨x,hx,hg⟩ := hb _ hc
    refine ⟨x,hx,?_⟩
    rw [gap,← sum_erase_add _ _ hn,hs]
    rw [gap] at hg
    change _ + (b ⬝ᵥ x)^2 - _ ≤ _
    linarith only [hg,hcost x]
  obtain ⟨x,hx,hg⟩ := ho (eraseNone S) ((card_eraseNone_of_notMem hn).trans hS)
  refine ⟨x,hx,?_⟩
  simp only [erase_eq_of_notMem hn] at hs
  rw [gap,hs]
  exact (sub_le_sub_left (hcost x) _).trans hg

theorem price_cut (hm : Minimum A w) (hv : 1 < ∑ i, v i)
    (hb : ∀ x, cost A v x ≤ (b ⬝ᵥ x)^2) : Completes A w b := by
  obtain ⟨t,ht,hw⟩ := pay_pos hm.pos v
  by_contra hn
  have hl := append_lost hm.lost hn v hb ht
  exact (pay_total w hv ht).not_ge (hm.least _ _ (append_full hm.full b) hw hl)

theorem outside (hm : Minimum A w) (hi : LinearIndependent ℝ (moment A))
    (hn : Fintype.card ι = r*(r+1)/2) (hu : ∀ i, sq (A i) = 1)
    (hb : 1 < sq b) : Completes A w b := by
  obtain ⟨v,hv,he⟩ := Joint.decompose hi hn hu b
  exact price_cut hm (hb.trans_eq hv.symm) (fun x => (he x).le)

end Link
end RA18.Weight
