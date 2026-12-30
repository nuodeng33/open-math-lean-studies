module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Ring

/-! From pointwise resolvent comparisons to a relative entropy comparison. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Photon

open Filter Real
open scoped Topology

variable {I J : Type*} [Fintype I] [Fintype J]

private def primitive (p q t : ℝ) : ℝ := p * (log (q + t * p) - log q)

private theorem primitive_deriv {p q t : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : 0 < p → 0 < q) (ht : 0 ≤ t) :
    HasDerivAt (primitive p q) (p ^ 2 / (q + t * p)) t := by
  unfold primitive
  rcases hq.eq_or_lt with he|he
  · have h : p = 0 := hp.eq_or_lt.elim Eq.symm (fun h => ((hpq h).ne he).elim)
    simpa [h] using hasDerivAt_const t (0 : ℝ)
  have hn := (add_pos_of_pos_of_nonneg he (mul_nonneg ht hp)).ne'
  have hd : HasDerivAt (fun x : ℝ => q + x * p) p t := by
    simpa only [one_mul] using ((hasDerivAt_id' t).mul_const p).const_add q
  simpa only [← mul_div_assoc,sq] using!
    (((hd.log hn).sub_const (log q)).const_mul p)

private theorem primitive_limit {p q : ℝ} (hp : 0 ≤ p) (hpq : 0 < p → 0 < q) :
    Tendsto (fun t => primitive p q t - p * log t) atTop (𝓝 (p * log (p / q))) := by
  rcases hp.eq_or_lt with he|he
  · simp [primitive,← he]
  have hq := hpq he
  have hz : Tendsto (fun t : ℝ => q / t + p) atTop (𝓝 p) := by
    simpa only [zero_add,id_eq] using
      ((tendsto_const_nhds (x := q)).div_atTop (tendsto_id (α := ℝ))).add_const p
  rw [log_div he.ne' hq.ne']
  refine (((hz.log he.ne').sub_const (log q)).const_mul p).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hdiv : q / t + p = (q + t * p) / t := by
    rw [add_div,mul_div_cancel_left₀ _ ht.ne']
  change p * (log (q / t + p) - log q) = primitive p q t - p * log t
  rw [primitive,hdiv,log_div (add_pos hq (mul_pos ht he)).ne' ht.ne']
  ring

private def total (p q : I → ℝ) (t : ℝ) : ℝ := ∑ i, primitive (p i) (q i) t

private theorem total_deriv {p q : I → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hpq : ∀ i, 0 < p i → 0 < q i)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (total p q) (∑ i, (p i)^2 / (q i + t * p i)) t :=
  HasDerivAt.fun_sum (fun i _ => primitive_deriv (hp i) (hq i) (hpq i) ht)

private theorem total_limit {p q : I → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1) (hpq : ∀ i, 0 < p i → 0 < q i) :
    Tendsto (fun t => total p q t - log t) atTop (𝓝 (∑ i, p i * log (p i / q i))) := by
  have he (t : ℝ) : total p q t - log t =
      ∑ i, (primitive (p i) (q i) t - p i * log t) := by
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,hp₁,one_mul,total]
  simp_rw [he]
  exact tendsto_finsetSum _ fun i _ => primitive_limit (hp i) (hpq i)

/-- Compare the two primitives on the positive ray and cancel the common
logarithmic term at infinity. Only the first column of each pair has mass one. -/
theorem scalar (p q : I → ℝ) (u v : J → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hu : ∀ j, 0 ≤ u j) (hv : ∀ j, 0 ≤ v j)
    (hp₁ : ∑ i, p i = 1) (hu₁ : ∑ j, u j = 1)
    (hpq : ∀ i, 0 < p i → 0 < q i) (huv : ∀ j, 0 < u j → 0 < v j)
    (h : ∀ t : ℝ, 0 < t → (∑ j, (u j)^2 / (v j + t * u j)) ≤
      ∑ i, (p i)^2 / (q i + t * p i)) :
    (∑ j, u j * log (u j / v j)) ≤ ∑ i, p i * log (p i / q i) := by
  have hd (t : ℝ) (ht : 0 ≤ t) :=
    (total_deriv hp hq hpq ht).fun_sub (total_deriv hu hv huv ht)
  have hm : MonotoneOn (fun t => total p q t - total u v t) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    intro t ht
    rw [interior_Ici,Set.mem_Ioi] at ht
    rw [(hd t ht.le).deriv]
    exact sub_nonneg.mpr (h t ht)
  refine le_of_tendsto_of_tendsto (total_limit hu hu₁ huv) (total_limit hp hp₁ hpq) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  apply sub_le_sub_right
  apply sub_nonneg.mp
  simpa only [total,primitive,zero_mul,add_zero,sub_self,mul_zero,Finset.sum_const_zero]
    using hm (Set.self_mem_Ici) ht ht

end LogRank.Photon
