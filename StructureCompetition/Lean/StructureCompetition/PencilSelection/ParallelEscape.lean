module

public import StructureCompetition.PencilSelection.ParallelRay

/-!
# Quadratic escape over the whole tail of separations

PARALLEL-REPAIR.md (7) and §4. A nonzero normalized coefficient
forces divergence both in the factor error and, for nonzero G,
in the resulting product error with the old readout held fixed.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def QuadraticLimit (E : ℝ → ℝ[X]) (W : ℝ[X]) : Prop :=
  ∀ j : ℕ, Tendsto (fun r => (C (-4/r^2) * E r).coeff j) atTop (𝓝 (W.coeff j))

theorem QuadraticLimit.mul {E : ℝ → ℝ[X]} {W : ℝ[X]} (h : QuadraticLimit E W) (G : ℝ[X]) :
    QuadraticLimit (fun r => E r * G) (W * G) := by
  intro j
  simp only [← mul_assoc,coeff_mul _ G]
  exact tendsto_finsetSum _ fun i _ => (h i.1).mul tendsto_const_nhds

theorem QuadraticLimit.escape {E : ℝ → ℝ[X]} {W : ℝ[X]} (h : QuadraticLimit E W)
    (hw : W ≠ 0) :
    ∃ j : ℕ, Tendsto (fun r => |(E r).coeff j|) atTop atTop := by
  have hn : ∃ j, W.coeff j ≠ 0 := by
    by_contra! h₁
    exact hw (by ext j; rw [h₁,coeff_zero])
  obtain ⟨j,hj⟩ := hn
  have ht : Tendsto (fun r : ℝ => r^2) atTop atTop := tendsto_pow_atTop (by decide)
  have ha := ht.atTop_mul_pos (abs_pos.mpr hj) (h j).abs
  refine ⟨j,(ha.atTop_mul_const (r := (1:ℝ)/4) (by norm_num)).congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  simp only [coeff_C_mul,abs_mul,abs_div,abs_neg,abs_of_pos (sq_pos_of_pos hr),
    abs_of_pos (by norm_num : (0:ℝ)<4)]
  field_simp

variable {D : Chart} {P : Prefix} {F G : ℝ[X]}

theorem GoodInfinity.quadratic (h : GoodInfinity D P) (hh : P.h ≠ 0)
    {m : ℝ → ℝ} (hm : Tendsto m atTop (𝓝 (D.midpoint P))) :
    QuadraticLimit (fun r => D.upperError P (m r) r⁻¹) (D.parallelVector P) := by
  intro j
  have ht := (h.parallel_cont hh _ j).comp (tendsto_inv_atTop_zero.prodMk_nhds hm)
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  simp only [Function.comp_apply,Chart.upperError]
  rw [plus_scale D P (m r) (inv_ne_zero hr.ne'),Entry.scale_error
    (pow_ne_zero _ (inv_ne_zero hr.ne')),← mul_assoc,← map_mul,inv_pow,← div_eq_mul_inv]

theorem GoodInfinity.escape (h : GoodInfinity D P) (hh : P.h ≠ 0)
    (hr : Realizes P F G D) (hg : G ≠ 0) (v : ℝ[X]) :
    ∃ (m : ℝ → ℝ) (E : ℝ → ℝ[X]), Tendsto m atTop (𝓝 (D.midpoint P)) ∧
      QuadraticLimit E (D.parallelVector P) ∧ D.parallelVector P ∉ P.V ∧
      (∃ i, Tendsto (fun r => |(E r).coeff i|) atTop atTop) ∧
      (∃ j, Tendsto (fun r => |((F+E r)*G+v-(F*G+v)).coeff j|) atTop atTop) ∧
      ∀ᶠ r in atTop, 0 < r ∧ E r ∈ P.D ∧
        mark P (F+E r) G (m r+r) ∧ mark P (F+E r) G (m r-r) := by
  obtain ⟨m,hm,he⟩ := h.midpoints hh
  have ht := h.quadratic hh hm
  have hn : D.parallelVector P ≠ 0 :=
    fun h₀ => h.parallel_nonzero hh (h₀.symm ▸ P.V.zero_mem)
  refine ⟨m,_,hm,ht,h.parallel_nonzero hh,ht.escape hn,?_,?_⟩
  · simpa only [add_mul,add_sub_add_right_eq_sub,add_sub_cancel_left]
      using (ht.mul G).escape (mul_ne_zero hn hg)
  filter_upwards [he,eventually_gt_atTop (0:ℝ)] with r h₁ h₂
  refine ⟨h₂,?_⟩
  simpa only [one_div,inv_inv] using
    h₁.2.adjusted h₁.1 (inv_ne_zero h₂.ne') hh hr

end
end StructureCompetition.PencilSelection
