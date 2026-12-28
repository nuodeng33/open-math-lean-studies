module

public import StructureCompetition.RealProjection.AtZero

/-! Cauchy's bound gives a uniform power cutoff for all roots in the second variable. -/
@[expose] public section
namespace StructureCompetition.RealProjection
open Polynomial Set Filter Topology
open scoped Polynomial
noncomputable section

open scoped NNReal

abbrev Curves := (PolyRing ℝ)[X]

lemma coeff_uniform (p : Curves) :
    ∃ B : ℝ≥0, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i ∈ Finset.range p.natDegree,
      ‖point ε (p.coeff i)‖₊ ≤ B := by
  let S := Finset.range p.natDegree
  let f := fun i => ‖point 0 (p.coeff i)‖₊
  let B : ℝ≥0 := S.sup f + 1
  refine ⟨B,?_⟩
  rw [Finset.eventually_all]
  intro i hi
  have he : f i < B := (Finset.le_sup (f := f) hi).trans_lt (lt_add_one _)
  have hh : ‖point 0 (p.coeff i)‖ < (B : ℝ) := NNReal.coe_lt_coe.mpr he
  refine eventually_nhdsWithin_of_eventually_nhds ?_
  exact ((point_continuous (p.coeff i)).norm.continuousAt.eventually
    (gt_mem_nhds hh)).mono fun _ h => NNReal.coe_le_coe.mp (le_of_lt h)

lemma cauchy_estimate {p : Curves} {B : ℝ≥0} {c ε : ℝ} {n : ℕ}
    (hc : 0 < c) (he : 0 < ε) (h1 : ε ≤ 1)
    (hu : ∀ i ∈ Finset.range p.natDegree, ‖point ε (p.coeff i)‖₊ ≤ B)
    (hl : c*ε^n ≤ |point ε p.leadingCoeff|) :
    ((p.map (point ε)).cauchyBound : ℝ) ≤ (B/c + 1)/ε^n := by
  have hpos : 0 < |point ε p.leadingCoeff| := (mul_pos hc (pow_pos he _)).trans_le hl
  have hp := abs_pos.mp hpos
  have hq : (Finset.range (p.map (point ε)).natDegree).sup
      (fun i => ‖(p.map (point ε)).coeff i‖₊) ≤ B := by
    rw [natDegree_map_of_leadingCoeff_ne_zero _ hp,Finset.sup_le_iff]
    exact fun i hi => by rw [coeff_map]; exact hu i hi

  rw [cauchyBound,NNReal.coe_add,NNReal.coe_one,NNReal.coe_div,
    leadingCoeff_map_of_leadingCoeff_ne_zero _ hp]
  have hnorm : (‖point ε p.leadingCoeff‖₊ : ℝ) = |point ε p.leadingCoeff| := Real.norm_eq_abs _
  rw [hnorm,add_div]
  apply add_le_add
  · rw [show (B:ℝ) / c / ε^n = B/(c*ε^n) by field_simp]
    exact div_le_div₀ B.coe_nonneg (NNReal.coe_le_coe.mpr hq) (by positivity) hl
  · rw [le_div_iff₀ (by positivity),one_mul]
    exact pow_le_one₀ he.le h1

theorem root_cutoff {p : Curves} (h : p ≠ 0) :
    ∃ (n : ℕ) (D : ℝ), 1 ≤ D ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ t ≥ D/ε^n, value (point ε) t p ≠ 0 := by
  obtain ⟨n,c,hc,hl⟩ := lower_at_zero (mt leadingCoeff_eq_zero.mp h)
  obtain ⟨B,hu⟩ := coeff_uniform p
  refine ⟨n,B/c+1,le_add_of_nonneg_left (by positivity),?_⟩
  filter_upwards [small_positive,hu,hl] with ε he he' hd
  intro t ht h0
  have hne : (p.map (point ε)) ≠ 0 := by
    have hp := abs_pos.mp ((mul_pos hc (pow_pos he.1 n)).trans_le hd)
    exact mt leadingCoeff_eq_zero.mpr
      (by rw [leadingCoeff_map_of_leadingCoeff_ne_zero _ hp]; exact hp)
  have hl' := NNReal.coe_lt_coe.mpr (IsRoot.norm_lt_cauchyBound hne (a := t) h0)
  have hn : |t| < (B/c+1)/ε^n := by
    rw [← Real.norm_eq_abs]
    exact hl'.trans_le (cauchy_estimate hc he.1 he.2 he' hd)
  exact hn.not_ge (ht.trans (le_abs_self _))

end

end StructureCompetition.RealProjection
