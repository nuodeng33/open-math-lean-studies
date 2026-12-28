module

public import ARealIndex.Smooth
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

namespace MultiplicationBudget.ARealIndex
open Set
noncomputable section

theorem continuous_dz (f : ℝ → ℝ → ℝ)
    (h : ContDiff ℝ 1 (fun p : ℝ × ℝ => f p.1 p.2)) :
    Continuous (fun p : ℝ × ℝ => dz f p.1 p.2) := by
  have hd := h.differentiable (by norm_num)
  have H : ContDiff ℝ 0 (fderiv ℝ (fun p : ℝ × ℝ => f p.1 p.2)) :=
    h.fderiv_right (by norm_num)
  convert H.continuous.clm_apply (continuous_const (y := ((0,1) : ℝ × ℝ))) using 1
  ext p; exact dz_fderiv f hd _ _

theorem cube_surjective (r : ℝ) : ∃ y : ℝ, y^3 = r := by
  let M := |r|+1
  have hM : 1 ≤ M := by dsimp [M]; linarith [abs_nonneg r]
  have hMM : M ≤ M^3 := by nlinarith [mul_nonneg (sub_nonneg.mpr hM) (sq_nonneg M)]
  have hMr : r ≤ M ∧ -M ≤ r := by
    dsimp [M]; constructor <;> linarith [le_abs_self r,neg_abs_le r]
  have hcont : Continuous (fun x : ℝ => x^3) := by fun_prop
  have H := intermediate_value_Icc (f := fun x : ℝ => x^3) (show -M ≤ M by linarith)
    hcont.continuousOn
  obtain ⟨y,_,hy⟩ := H (show r ∈ Icc ((-M)^3) (M^3) by
    constructor <;> nlinarith)
  exact ⟨y,hy⟩

theorem cubic_root (c b : ℝ) (hc : c ≠ 0) (hb : b ≠ 0) :
    ∃ y₀ : ℝ, 4*c*y₀^3+b = 0 ∧ y₀ ≠ 0 := by
  obtain ⟨y,hy⟩ := cube_surjective (-b/(4*c))
  have hzero : 4*c*y^3+b = 0 := by rw [hy]; field_simp; ring
  refine ⟨y,hzero,?_⟩
  intro hy0
  rw [hy0] at hzero
  simp at hzero
  contradiction

-- The proof uses the genuine product metric topology and derivative on real intervals.
-- H is the normalized radial component; J is the normalized tangential component.
theorem local_crossing (H J : ℝ → ℝ → ℝ) (c b : ℝ)
    (hc : c ≠ 0) (hb : b ≠ 0)
    (hH : ContDiff ℝ 1 (fun p : ℝ × ℝ => H p.1 p.2))
    (hJ : Continuous (fun p : ℝ × ℝ => J p.1 p.2))
    (h₀ : ∀ y, H 0 y = 4*c*y^3+b)
    (hJ₀ : ∀ y, J 0 y = 3*c*y^2) :
    ∃ y₀ ε δ : ℝ, y₀ ≠ 0 ∧ H 0 y₀ = 0 ∧ 0 < ε ∧ 0 < δ ∧
      ∀ t, |t| < δ →
        (∃! y : ℝ, y ∈ Icc (y₀-ε) (y₀+ε) ∧ H t y = 0) ∧
        ∀ y ∈ Icc (y₀-ε) (y₀+ε), 0 < c*dz H t y ∧ 0 < c*J t y := by
  obtain ⟨y₀,hy₀,hyne⟩ := cubic_root c b hc hb
  have hroot : H 0 y₀ = 0 := (h₀ y₀).trans hy₀
  have hD₀ : dz H 0 y₀ = 12*c*y₀^2 := by
    unfold dz
    rw [show H 0 = fun y => 4*c*y^3+b from funext h₀]
    have D := (((hasDerivAt_id y₀).pow 3).const_mul (4*c)).add_const b
    convert HasDerivAt.deriv D using 1
    all_goals norm_num [id_eq]
    ring
  let U : Set (ℝ × ℝ) := {p | 0 < c*dz H p.1 p.2} ∩ {p | 0 < c*J p.1 p.2}
  have hopen : IsOpen U := by
    have Hc := continuous_dz H hH
    exact (isOpen_lt continuous_const (continuous_const.mul Hc)).inter
      (isOpen_lt continuous_const (continuous_const.mul hJ))
  have hmem : (0,y₀) ∈ U := by
    constructor
    · change 0 < c*dz H 0 y₀
      rw [hD₀]
      have hh : 0 < c^2*y₀^2 := mul_pos (sq_pos_of_ne_zero hc) (sq_pos_of_ne_zero hyne)
      nlinarith
    · change 0 < c*J 0 y₀
      rw [hJ₀]
      have hh : 0 < c^2*y₀^2 := mul_pos (sq_pos_of_ne_zero hc) (sq_pos_of_ne_zero hyne)
      nlinarith
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hopen (0,y₀) hmem
  let ε := r/2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hsign (t y : ℝ) (ht : |t| < r) (hy : y ∈ Icc (y₀-ε) (y₀+ε)) :
      0 < c*dz H t y ∧ 0 < c*J t y := by
    change (t,y) ∈ U
    apply hball
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,sub_zero]
    refine ⟨ht,?_⟩
    rw [abs_lt]
    dsimp [ε] at hy
    exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have hslice (t : ℝ) : Continuous (fun y => c*H t y) := by
    have hp : Continuous (fun y : ℝ => (t,y)) := by fun_prop
    exact continuous_const.mul (hH.continuous.comp hp)
  have hmono (t : ℝ) (ht : |t| < r) :
      StrictMonoOn (fun y => c*H t y) (Icc (y₀-ε) (y₀+ε)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hslice t).continuousOn
    intro y hy
    have HD : DifferentiableAt ℝ (H t) y := by
      have hp : DifferentiableAt ℝ (fun y : ℝ => (t,y)) y := by fun_prop
      exact (hH.differentiable (by norm_num) (t,y)).comp y hp
    rw [(HD.hasDerivAt.const_mul c).deriv]
    exact (hsign t y ht (interior_subset hy)).1
  have hleft : c*H 0 (y₀-ε) < 0 := by
    have hm := hmono 0 (by simpa using hr)
      (left_mem_Icc.mpr (by linarith : y₀-ε ≤ y₀+ε))
      (show y₀ ∈ Icc (y₀-ε) (y₀+ε) by constructor <;> linarith)
      (by linarith : y₀-ε < y₀)
    simpa [hroot] using hm
  have hright : 0 < c*H 0 (y₀+ε) := by
    have hm := hmono 0 (by simpa using hr)
      (show y₀ ∈ Icc (y₀-ε) (y₀+ε) by constructor <;> linarith)
      (right_mem_Icc.mpr (by linarith : y₀-ε ≤ y₀+ε))
      (by linarith : y₀ < y₀+ε)
    simpa [hroot] using hm
  have hrow (y : ℝ) : Continuous (fun t => c*H t y) := by
    have hp : Continuous (fun t : ℝ => (t,y)) := by fun_prop
    exact continuous_const.mul (hH.continuous.comp hp)
  let V : Set ℝ := {t | c*H t (y₀-ε) < 0} ∩ {t | 0 < c*H t (y₀+ε)}
  have hv : IsOpen V := (isOpen_lt (hrow _) continuous_const).inter
    (isOpen_lt continuous_const (hrow _))
  obtain ⟨s,hs,hsball⟩ := Metric.isOpen_iff.mp hv 0 ⟨hleft,hright⟩
  let δ := min r s
  have hδ : 0 < δ := lt_min hr hs
  refine ⟨y₀,ε,δ,hyne,hroot,hε,hδ,?_⟩
  intro t ht
  have htr : |t| < r := lt_of_lt_of_le ht (min_le_left _ _)
  have hts : |t| < s := lt_of_lt_of_le ht (min_le_right _ _)
  have hv' : t ∈ V := hsball (by simpa [Metric.mem_ball,Real.dist_eq] using hts)
  have hav : 0 ∈ Icc (c*H t (y₀-ε)) (c*H t (y₀+ε)) :=
    ⟨le_of_lt hv'.1,le_of_lt hv'.2⟩
  obtain ⟨y,hy,hzero⟩ := intermediate_value_Icc (f := fun y => c*H t y)
    (show y₀-ε ≤ y₀+ε by linarith) (hslice t).continuousOn hav
  have hz : H t y = 0 := (mul_eq_zero.mp hzero).resolve_left hc
  refine ⟨⟨y,⟨hy,hz⟩,?_⟩,fun z hz => hsign t z htr hz⟩
  intro z hz'
  exact (hmono t htr).injOn hz'.1 hy (by simp [hz'.2,hz])

end
end MultiplicationBudget.ARealIndex
