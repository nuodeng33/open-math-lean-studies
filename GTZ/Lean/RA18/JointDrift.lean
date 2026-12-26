module

public import RA18.TightMin
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Algebra.Order.Star.Real

/-! An elementary directional test at a minimum where all the
rows and their positive weights may move at once. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight
open Matrix Finset
variable {ι : Type} [Fintype ι] {r s n : ℕ}
    {A : Matrix ι (Fin r) ℝ} {B : Matrix ι (Fin s) ℝ} {w : ι → ℝ}

open Filter Topology
open scoped Classical
namespace Joint

def shift (A H : Matrix ι (Fin r) ℝ) (t : ℝ) := A + t • H

theorem shift_full (ha : Function.Injective A.mulVec) (H : Matrix ι (Fin r) ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), Function.Injective (shift A H t).mulVec := by
  have hc : Continuous (shift A H) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hc' := (hc.matrix_transpose.matrix_mul hc).matrix_det
  have hg : (Aᵀ * A).PosDef := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact PosDef.conjTranspose_mul_self A ha
  have hs : (-( (shift A H 0)ᵀ * shift A H 0).det) < 0 := by
    simpa [shift] using hg.det_pos
  filter_upwards [negative_near hc'.neg hs] with t ht
  have hz := mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (neg_neg_iff_pos.mp ht).ne'))
  intro x y h
  apply hz
  rw [← mulVec_mulVec,← mulVec_mulVec,h]

def select (S : Finset ι) (w : ι → ℝ) (i : ι) : ℝ :=
  (if i ∈ S then 1 else 0) - w i

theorem gap_as_sum (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ) (S : Finset ι)
    (x : Fin r → ℝ) :
    gap A w S x = ∑ i, select S w i * ((A *ᵥ x) i)^2 := by
  unfold gap cost select
  simp only [sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib]
  rw [← sum_filter]
  simp

def rate (A H : Matrix ι (Fin r) ℝ) (w v : ι → ℝ) (S : Finset ι) (x : Fin r → ℝ)
    (t : ℝ) : ℝ :=
  ∑ i, (select S w i * (2 * (A *ᵥ x) i * (H *ᵥ x) i + t * ((H *ᵥ x) i)^2) -
    v i * ((A *ᵥ x) i + t * (H *ᵥ x) i)^2)

theorem move (A H : Matrix ι (Fin r) ℝ) (w v : ι → ℝ) (S : Finset ι)
    (x : Fin r → ℝ) (t : ℝ) :
    gap (shift A H t) (drift w v t) S x = gap A w S x + t * rate A H w v S x t := by
  rw [gap_as_sum,gap_as_sum,rate,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [shift,add_mulVec,smul_mulVec,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  unfold select drift
  ring

theorem rate_cont (A H : Matrix ι (Fin r) ℝ) (w v : ι → ℝ) (S : Finset ι)
    (x : Fin r → ℝ) : Continuous (rate A H w v S x) := by
  unfold rate
  fun_prop

theorem inactive (H : Matrix ι (Fin r) ℝ) (v : ι → ℝ) {S : Finset ι}
    (h : ¬ Wins A w S) :
    ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), ∃ x : Fin r → ℝ, x ≠ 0 ∧
      gap (shift A H t) (drift w v t) S x ≤ 0 := by
  unfold Wins at h
  push Not at h
  obtain ⟨x,hx⟩ := h
  have hz : gap A w S x < 0 := sub_neg.mpr hx
  have hc : Continuous fun t => gap A w S x + t * rate A H w v S x t :=
    continuous_const.add (continuous_id.mul (rate_cont A H w v S x))
  filter_upwards [negative_near hc (by simpa using hz)] with t ht
  rw [← move] at ht
  exact ⟨x,fun he => ht.ne (he ▸ gap_zero _ _ _),ht.le⟩


theorem no_descent (hm : Minimum A w)
    (z : ↥(tightSets A w) → Fin r → ℝ)
    (hz : ∀ S, z S ≠ 0 ∧ gap A w S.val (z S) = 0)
    (H : Matrix ι (Fin r) ℝ) (v : ι → ℝ) (hv : ∑ i, v i < 0)
    (hr : ∀ S, rate A H w v S.val (z S) 0 < 0) : False := by
  have hl : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), Obstructed (shift A H t) (drift w v t) := by
    unfold Obstructed
    rw [Filter.eventually_all]
    intro S
    by_cases hc : S.card = r
    · by_cases hs : Wins A w S
      · let T : ↥(tightSets A w) := ⟨S,mem_tight.mpr ⟨hc,hs⟩⟩
        filter_upwards [small_positive, negative_near (rate_cont _ _ _ _ _ _) (hr T)]
          with t ht hu _
        refine ⟨z T,(hz T).1,?_⟩
        rw [show S = T.val from rfl,move,(hz T).2,zero_add]
        exact (mul_neg_of_pos_of_neg ht hu).le
      exact (inactive H v hs).mono fun _ he _ => he
    exact Filter.Eventually.of_forall fun _ he => (hc he).elim
  obtain ⟨t,ht,hfull,hpos,hlose⟩ :=
    (small_positive.and ((shift_full hm.full H).and ((drift_pos hm.pos v).and hl))).exists
  have hmin := hm.least _ _ hfull hpos hlose
  unfold drift at hmin
  rw [sum_add_distrib,← mul_sum] at hmin
  exact (not_lt_of_ge hmin) (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg ht hv))

end Joint
end RA18.Weight
