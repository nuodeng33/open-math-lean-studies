import MAISO4Compact
import Mathlib.Analysis.Analytic.Basic
/-! # Endpoint obstruction at the exact one-sided germ
The function on the right of the cap is unrestricted. Equality with an
analytic function is forbidden even when imposed only on a left-open germ. -/
open scoped BigOperators Classical Topology
open Filter Set MeasureTheory
namespace MAIS.O4.Endpoint
noncomputable section
open O4FirstCap Rank SparseUniform

def P (q : ℝ) : ℝ → ℝ := frontier 3 2 (1-q)

def Expansion (f : ℝ → ℝ) (C k d : ℝ) : Prop :=
  Tendsto (fun t : ℝ => (f (1-t^2)-C-k*t^2)/t^3) (𝓝[>] 0) (𝓝 d)

def Extension (f : ℝ → ℝ) : Prop :=
  ∃ g : ℝ → ℝ, AnalyticAt ℝ g 1 ∧ f =ᶠ[𝓝[<] (1:ℝ)] g

variable {f g : ℝ → ℝ} {C C' k k' d d' : ℝ}

theorem cap_path : Tendsto (fun t : ℝ => 1-t^2) (𝓝[>] 0) (𝓝[<] 1) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub
      ((show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).pow 2)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    exact sub_lt_self _ (sq_pos_of_pos ht)

theorem Expansion.congr (h : Expansion f C k d) (he : f =ᶠ[𝓝[<] (1:ℝ)] g) :
    Expansion g C k d := by
  exact Tendsto.congr' (by filter_upwards [cap_path.eventually he] with t ht; rw [ht]) h

theorem Expansion.quadratic (h : Expansion f C k d) :
    Tendsto (fun t : ℝ => (f (1-t^2)-C)/t^2) (𝓝[>] 0) (𝓝 k) := by
  have ht : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have he := (Tendsto.mul (show Tendsto _ _ _ from h) ht).add (tendsto_const_nhds (x:=k))
  rw [mul_zero,zero_add] at he
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t htt
  change 0 < t at htt
  field_simp
  ring

theorem Expansion.constant (h : Expansion f C k d) :
    Tendsto (fun t : ℝ => f (1-t^2)) (𝓝[>] 0) (𝓝 C) := by
  have ht : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have he := (h.quadratic.mul (ht.pow 2)).add (tendsto_const_nhds (x:=C))
  norm_num only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_add] at he
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t htt
  change 0 < t at htt
  field_simp
  ring

theorem Expansion.unique (h : Expansion f C k d) (h' : Expansion f C' k' d') :
    C=C' ∧ k=k' ∧ d=d' := by
  obtain rfl := tendsto_nhds_unique h.constant h'.constant
  obtain rfl := tendsto_nhds_unique h.quadratic h'.quadratic
  exact ⟨rfl,rfl,tendsto_nhds_unique h h'⟩

theorem analytic_even (h : AnalyticAt ℝ g 1) : ∃ k, Expansion g (g 1) k 0 := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨A,hA⟩ := Asymptotics.isBigO_iff.mp (hp.isBigO_sub_partialSum_pow 2)
  have ht : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hm : Tendsto (fun x : ℝ => -(x^2)) (𝓝[>] 0) (𝓝 0) := by simpa using (ht.pow 2).neg
  refine ⟨-p.coeff 1,squeeze_zero_norm' (a := fun t : ℝ => A*t) ?_ ?_⟩
  · filter_upwards [hm.eventually hA,self_mem_nhdsWithin] with t hB ht'
    change 0 < t at ht'
    have he : p.partialSum 2 (-(t^2)) = g 1 + (-(t^2))*p.coeff 1 := by
      unfold FormalMultilinearSeries.partialSum
      rw [Finset.sum_range_succ,Finset.sum_range_one,hp.coeff_zero,
        FormalMultilinearSeries.apply_eq_pow_smul_coeff,pow_one,smul_eq_mul]
    rw [he] at hB
    rw [norm_div,Real.norm_eq_abs (t^3),abs_of_pos (by positivity)]
    apply (div_le_iff₀ (by positivity)).mpr
    convert hB using 1
    · congr 1;ring
    · simp only [Real.norm_eq_abs,abs_neg,abs_pow,abs_of_pos ht']
      ring
  · simpa using (tendsto_const_nhds (x:=A)).mul ht

theorem obstruction (h : Expansion f C k d) (hd : d ≠ 0) : ¬ Extension f := by
  rintro ⟨g,hg,he⟩
  obtain ⟨u,hu⟩ := analytic_even hg
  exact hd ((h.congr he).unique hu).2.2

#print axioms obstruction

end
end MAIS.O4.Endpoint
