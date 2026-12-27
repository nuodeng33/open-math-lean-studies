import SevenRadialActualDirection
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 2500000

/-- Strict non-anchor cube coordinates make the anchor unique. The radial
coordinate itself lies in (0,1], exactly as in the original unit cube. -/
def anchorChartRanges (n:ℕ) (i:Fin (n+1)) : Set ℝ :=
  if i=0 then Ioc 0 1 else Ioo (-1) 1

def anchorChartRegion {n:ℕ} (w:Fin (n+1)→ℕ) (σ:ℝ) : Set (Fin (n+1)→ℝ) :=
  {y | y 0=σ * |y 0| ∧ 0 < |y 0| ∧ |y 0| ≤ 1 ∧
    ∀ i:Fin (n+1), i≠0→|y i| < (anchorRadius w y)^w i}

private theorem anchorRadius_pow {n:ℕ} (w:Fin (n+1)→ℕ)
    (hw:0<w 0) (y:Fin (n+1)→ℝ) :
    (anchorRadius w y)^w 0=|y 0| := by
  unfold anchorRadius
  rw [←Real.rpow_natCast,←Real.rpow_mul (abs_nonneg _),
    inv_mul_cancel₀ (by exact_mod_cast hw.ne'),Real.rpow_one]

/-- The actual weighted chart maps precisely onto the physical unique
maximizer region with its genuine sign. This is a two-sided image theorem,
not a proposed coordinate law. -/
theorem anchorChart_image_exact {n:ℕ} (w:Fin (n+1)→ℕ) (σ:ℝ)
    (hσ : |σ| = 1) (hw:0<w 0) :
    weightedChart w σ '' (univ.pi (anchorChartRanges n))=anchorChartRegion w σ := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    have hx0 : x 0∈Ioc (0:ℝ) 1 := by
      simpa [anchorChartRanges] using (Set.mem_univ_pi.mp hx) 0
    have hpos:=hx0.1
    have htop : (weightedChart w σ x) 0=σ*x 0^w 0 := by simp [weightedChart]
    have habs : |(weightedChart w σ x) 0| = x 0^w 0 := by
      rw [htop,abs_mul,hσ,one_mul,abs_of_nonneg (pow_nonneg hpos.le _)]
    change (weightedChart w σ x) 0=σ * |(weightedChart w σ x) 0| ∧
      0 < |(weightedChart w σ x) 0| ∧ |(weightedChart w σ x) 0| ≤ 1 ∧ _
    refine ⟨by rw [habs,htop],by rw [habs]; exact pow_pos hpos _,by rw [habs]; exact pow_le_one₀ hpos.le hx0.2,?_⟩
    intro i hi
    have hxi : x i∈Ioo (-1:ℝ) 1 := by
      simpa [anchorChartRanges,hi] using (Set.mem_univ_pi.mp hx) i
    rw [anchorRadius_chart w σ hσ hw x hpos]
    simp only [weightedChart,hi,ite_false,abs_mul,abs_of_nonneg (pow_nonneg hpos.le _)]
    have hh : |x i| < 1 := abs_lt.mpr hxi
    simpa only [one_mul] using mul_lt_mul_of_pos_right hh (pow_pos hpos (w i))
  · intro hy
    change y 0=σ * |y 0| ∧ 0 < |y 0| ∧ |y 0| ≤ 1 ∧ _ at hy
    rcases hy with ⟨hy0,hypos,hyle,hrest⟩
    let r:=anchorRadius w y
    have hr:0<r:=Real.rpow_pos_of_pos hypos _
    have hr1:r≤1:=Real.rpow_le_one hypos.le hyle (inv_nonneg.mpr (Nat.cast_nonneg _))
    let x : Fin (n+1)→ℝ := fun i=>if i=0 then r else y i/r^w i
    have hx0:x 0=r:=by simp [x]
    have hx:x∈univ.pi (anchorChartRanges n) := by
      apply Set.mem_univ_pi.mpr
      intro i
      by_cases hi:i=0
      · subst i
        simpa [anchorChartRanges,hx0] using (show r∈Ioc (0:ℝ) 1 from ⟨hr,hr1⟩)
      · simp only [anchorChartRanges,hi,ite_false,x]
        apply abs_lt.mp
        rw [abs_div,abs_of_nonneg (pow_nonneg hr.le _)]
        exact (div_lt_one (pow_pos hr _)).mpr (hrest i hi)
    refine ⟨x,hx,?_⟩
    funext i
    by_cases hi:i=0
    · subst i
      simp only [weightedChart,ite_true,hx0]
      rw [anchorRadius_pow w hw y]
      exact hy0.symm
    · simp only [weightedChart,hi,ite_false,hx0,x]
      exact div_mul_cancel₀ _ (pow_ne_zero _ hr.ne')

#print axioms anchorChart_image_exact
end
end ChapterSixVolume
