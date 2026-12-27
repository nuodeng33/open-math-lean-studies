module

public import RA18.ExcessReturn
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! A one-sided rank test on the squares of the restricted witnesses. -/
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

theorem cover_column (hm : Few T A w) {v : ι → ℝ}
    (hs : ∑ i, v i ≤ 0) (hn : ∀ S, 0 ≤ (P.M *ᵥ v) S) :
    ∑ i, v i = 0 ∧ ∀ (S : T) (i : ι), v i * P.F S i = 0 := by
  have hu : Tendsto (fun _ : ℝ => scaled A w) (𝓝 0) (𝓝 (scaled A w)) :=
    tendsto_const_nhds
  have hv : Tendsto (drift w v) (𝓝 0) (𝓝 w) := by
    have h : Continuous (drift w v) := by unfold drift; fun_prop
    simpa only [ContinuousAt,show drift w v 0 = w by ext; simp [drift]] using h.continuousAt (x := 0)
  have h := (return_to hm.pos hu hv).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  obtain ⟨s,hp,hg,hf⟩ := (small_positive.and
    ((h.eventually (regular hm.full hm.pos)).and (h.eventually hm.protected))).exists
  let d := drift w v s
  let H := restore (scaled A w) d
  change Function.Injective H.mulVec ∧ ∀ i, 0 < d i at hg
  have test (S : T) : Test H d S.val (P.F S) (P.C S) := by
    refine ⟨P.support S,P.nz S,?_,?_⟩
    · intro x
      rw [show scaled H d = _ from scaled_restore _ hg.2]
      exact P.orth S x
    rw [P.energy]
    have he : 0 ≤ ∑ i, v i * P.F S i ^ 2 := by
      simpa only [M,mulVec,dotProduct,of_apply,mul_comm] using hn S
    simp only [d,drift,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
    exact le_add_of_nonneg_right (mul_nonneg hp.le he)
  have hb : blocked T (H,d) :=
    fun S hS => (test ⟨S,hS⟩).loses (hm.rank S hS) hg.1 hg.2
  have hd : ∑ i, d i = ∑ i, w i + s * ∑ i, v i := by
    simp only [d,drift,sum_add_distrib,mul_sum]
  obtain ⟨he,hw⟩ := hf hb (hd.trans_le
    (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hp.le hs)))
  change ∑ i, d i = ∑ i, w i at he
  refine ⟨(mul_eq_zero.mp (show s * ∑ i, v i = 0 by linarith only [hd,he])).resolve_left hp.ne',?_⟩
  intro S i
  by_cases hi : i ∈ S.val
  · obtain ⟨_,_,_,_,hk⟩ := (test S).exact_fit (hm.rank _ S.property) hg.1 hg.2
      (hw _ S.property)
    have he' : P.C S i = (w i + s * v i) * P.F S i := hk i hi
    apply mul_left_cancel₀ hp.ne'
    linarith only [he',P.inside S i hi]
  simp [P.support S i hi]

theorem no_descent (hm : Few T A w) {v : ι → ℝ}
    (hs : ∑ i, v i ≤ 0) (hn : ∀ S, 0 ≤ (P.M *ᵥ v) S) : v = 0 := by
  have hf (S : T) := (P.cover_column hm hs hn).2 S
  funext i
  by_contra hi
  let a : ι → ℝ := Pi.single i (-1:ℝ)
  have ha : (∑ j, a j) < 0 := by simp [a]
  have hz (S : T) : 0 ≤ (P.M *ᵥ a) S := by
    have he := (mul_eq_zero.mp (hf S i)).resolve_left hi
    simp [a,mulVec_single,M,he]
  exact ha.ne (P.cover_column hm ha.le hz).1

end Chart

end RA18.Weight.Excess
