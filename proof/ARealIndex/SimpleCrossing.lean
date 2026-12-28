module

public import ARealIndex.AxialExhaustion

@[expose] public section

namespace MultiplicationBudget.ARealIndex
open Set
noncomputable section

theorem local_simple (H J : ℝ → ℝ → ℝ) (c y₀ r₀ : ℝ)
    (hc : c ≠ 0) (hr₀ : 0 < r₀)
    (hH : ContDiff ℝ 1 (fun p : ℝ × ℝ => H p.1 p.2))
    (hJ : Continuous (fun p : ℝ × ℝ => J p.1 p.2))
    (hroot : H 0 y₀ = 0)
    (hD₀ : 0 < c*dz H 0 y₀)
    (hJ₀ : 0 < c*J 0 y₀) :
    ∃ ε δ : ℝ, 0 < ε ∧ ε < r₀ ∧ 0 < δ ∧
      ∀ t, |t| < δ →
        (∃! y : ℝ, y ∈ Ioo (y₀-ε) (y₀+ε) ∧ H t y = 0) ∧
        ∀ y ∈ Ioo (y₀-ε) (y₀+ε), 0 < c*dz H t y ∧ 0 < c*J t y := by
  let U : Set (ℝ × ℝ) := {p | 0 < c*dz H p.1 p.2} ∩ {p | 0 < c*J p.1 p.2}
  have hopen : IsOpen U := by
    have Hc := continuous_dz H hH
    exact (isOpen_lt continuous_const (continuous_const.mul Hc)).inter
      (isOpen_lt continuous_const (continuous_const.mul hJ))
  have hmem : (0,y₀) ∈ U := by
    constructor
    · change 0 < c*dz H 0 y₀
      exact hD₀
    · change 0 < c*J 0 y₀
      exact hJ₀
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hopen (0,y₀) hmem
  let ε := min r r₀/2
  have hε : 0 < ε := div_pos (lt_min hr hr₀) (by norm_num)
  have hεr : ε < r := by dsimp [ε]; linarith [min_le_left r r₀]
  have hεr₀ : ε < r₀ := by dsimp [ε]; linarith [min_le_right r r₀]
  have hsign (t y : ℝ) (ht : |t| < r) (hy : y ∈ Icc (y₀-ε) (y₀+ε)) :
      0 < c*dz H t y ∧ 0 < c*J t y := by
    change (t,y) ∈ U
    apply hball
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,sub_zero]
    refine ⟨ht,?_⟩
    rw [abs_lt]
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
  refine ⟨ε,δ,hε,hεr₀,hδ,?_⟩
  intro t ht
  have htr : |t| < r := lt_of_lt_of_le ht (min_le_left _ _)
  have hts : |t| < s := lt_of_lt_of_le ht (min_le_right _ _)
  have hv' : t ∈ V := hsball (by simpa [Metric.mem_ball,Real.dist_eq] using hts)
  have hav : 0 ∈ Icc (c*H t (y₀-ε)) (c*H t (y₀+ε)) :=
    ⟨le_of_lt hv'.1,le_of_lt hv'.2⟩
  obtain ⟨y,hy,hzero⟩ := intermediate_value_Icc (f := fun y => c*H t y)
    (show y₀-ε ≤ y₀+ε by linarith) (hslice t).continuousOn hav
  have hz : H t y = 0 := (mul_eq_zero.mp hzero).resolve_left hc
  have hyopen : y ∈ Ioo (y₀-ε) (y₀+ε) := by
    constructor
    · by_contra Hbad
      have he : y = y₀-ε := le_antisymm (le_of_not_gt Hbad) hy.1
      rw [he] at hz
      have HH : c*H t (y₀-ε) < 0 := hv'.1
      rw [hz,mul_zero] at HH
      exact (lt_irrefl _ HH)
    · by_contra Hbad
      have he : y = y₀+ε := le_antisymm hy.2 (le_of_not_gt Hbad)
      rw [he] at hz
      have HH : 0 < c*H t (y₀+ε) := hv'.2
      rw [hz,mul_zero] at HH
      exact (lt_irrefl _ HH)
  refine ⟨⟨y,⟨hyopen,hz⟩,?_⟩,fun z hz => hsign t z htr (Ioo_subset_Icc_self hz)⟩
  intro z hz'
  exact (hmono t htr).injOn (Ioo_subset_Icc_self hz'.1) hy (by simp [hz'.2,hz])

end
end MultiplicationBudget.ARealIndex
