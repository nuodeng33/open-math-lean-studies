module
public import GridBudget
public import FaceLaw
@[expose] public section

/-! Geometry of a single 2×2 open cell in the ±64 cube. -/
open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal
noncomputable section
namespace MAIS.CoinLine.Mixed.Geometry.Grid
variable {v : ℝ≥0} {b : Point} {d i : ℕ}

def coord (a : ℕ) := (a:ℝ)-64
def Box.toHidden (b : Box) : Hidden := (coord b.x, coord b.y, coord b.z)
def strip (a : ℕ) := Ioo (coord (2*a)) (coord (2*a+2))
def rect (i : ℕ) : Set Point := strip (u i) ×ˢ strip (w i)

theorem strip_bounds {x : ℝ} {a : ℕ} (ha : a < 64) (h : x ∈ strip a) :
    -64 < x ∧ x < 64 := by
  have hh : (a:ℝ) ≤ 63 := by exact_mod_cast (show a ≤ 63 by omega)
  simp only [strip,coord,mem_Ioo,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at h
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) a]

theorem strip_unique {x : ℝ} {a b : ℕ} (ha : x ∈ strip a) (hb : x ∈ strip b) : a=b := by
  simp only [strip,coord,mem_Ioo,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at ha hb
  rcases lt_trichotomy a b with h|h|h
  · have : (a:ℝ)+1 ≤ b := by exact_mod_cast h
    linarith
  · exact h
  · have : (b:ℝ)+1 ≤ a := by exact_mod_cast h
    linarith

theorem sqr_real (a : ℕ) : (sqr a:ℝ) = coord a ^ 2 := by
  unfold sqr coord
  rcases le_total a 64 with ha|ha
  · rw [Nat.sub_eq_zero_of_le ha,Nat.cast_add,Nat.cast_pow,Nat.cast_pow,Nat.cast_zero,
      Nat.cast_sub ha]
    norm_num
    ring
  · rw [Nat.sub_eq_zero_of_le ha,Nat.cast_add,Nat.cast_pow,Nat.cast_pow,Nat.cast_zero,
      Nat.cast_sub ha]
    norm_num

theorem strip_sq {x : ℝ} {a : ℕ} (h : x ∈ strip a) :
    (min (sqr (2*a)) (sqr (2*a+2)) : ℕ) ≤ (x^2:ℝ) ∧
       x^2 ≤ ((max (sqr (2*a)) (sqr (2*a+2)):ℕ):ℝ) := by
  rw [Nat.cast_min,Nat.cast_max,sqr_real,sqr_real]
  rcases h with ⟨hl,hr⟩
  by_cases ha : a < 32
  · have hh : coord (2*a+2) ≤ 0 := by
      apply sub_nonpos.mpr
      exact_mod_cast (show 2*a+2 ≤ 64 by omega)
    have h1 := pow_le_pow_left₀ (neg_nonneg.mpr hh) (neg_le_neg hr.le) 2
    have h2 := pow_le_pow_left₀ (neg_nonneg.mpr (hr.le.trans hh)) (neg_le_neg hl.le) 2
    simp only [neg_sq] at h1 h2
    exact ⟨min_le_of_right_le h1,le_max_of_le_left h2⟩
  · have hh : 0 ≤ coord (2*a) := by
      apply sub_nonneg.mpr
      exact_mod_cast (show 64 ≤ 2*a by omega)
    exact ⟨min_le_of_left_le (pow_le_pow_left₀ hh hl.le 2),
      le_max_of_le_right (pow_le_pow_left₀ (hh.trans hl.le) hr.le 2)⟩

theorem rect_sq (h : b ∈ rect i) :
    (lower i:ℝ) ≤ a2 64 b ∧ a2 64 b ≤ (upper i:ℝ) := by
  have hu := strip_sq h.1
  have hw := strip_sq h.2
  unfold lower upper a2
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_add,Nat.cast_add,show ((4096:ℕ):ℝ) = 64^2 by norm_num]
  exact ⟨add_le_add (add_le_add le_rfl hu.1) hw.1,add_le_add (add_le_add le_rfl hu.2) hw.2⟩

theorem rect_m (i : ℕ) : MeasurableSet (rect i) := measurableSet_Ioo.prod measurableSet_Ioo

theorem strip_volume (a : ℕ) : volume.real (strip a) = 2 := by
  rw [strip,Real.volume_real_Ioo]
  simp [coord]

theorem rect_volume (i : ℕ) : volume.real (rect i) = 4 := by
  change ((volume : Measure ℝ).prod volume).real (strip (u i) ×ˢ strip (w i)) = 4
  rw [measureReal_prod_prod,strip_volume,strip_volume]
  norm_num

theorem patch_lower (hv : v ≠ 0) (hd : upper i ≤ d^2) :
    (448:ℝ)/(22*upper i*d) ≤ (hiddenLaw v).real (patch 64 (rect i)) := by
  rw [patch_mass hv (by norm_num) (rect_m i)]
  have hc : Continuous (angular 64) := by
    unfold angular a2
    fun_prop (disch := intros; positivity)
  have hs : rect i ⊆ Icc (coord (2*u i),coord (2*w i))
        (coord (2*u i+2),coord (2*w i+2)) :=
    fun _ h => ⟨⟨h.1.1.le,h.2.1.le⟩,⟨h.1.2.le,h.2.2.le⟩⟩
  have hu : 0 < (upper i:ℝ) := by unfold upper; positivity
  have hd' : 0 < (d:ℝ) := by
    have h := show 0 < d from Nat.pos_of_ne_zero (fun he => by
      rw [he] at hd
      norm_num at hd
      rw [hd] at hu
      simp at hu)
    exact_mod_cast h
  have hl : ∀ b ∈ rect i, 112/(22*upper i*d) ≤ angular 64 b := by
    intro b hb
    have ha := a2_pos (n := 64) (by norm_num) b
    have hu' := (rect_sq hb).2
    have hd'' : (upper i:ℝ) ≤ (d:ℝ)^2 := by exact_mod_cast hd
    have hle : √(a2 64 b) ≤ d := Real.sqrt_le_iff.mpr ⟨hd'.le,hu'.trans hd''⟩
    have hle' : π * (a2 64 b) * √(a2 64 b) ≤ 22/7 * upper i * d :=
      mul_le_mul (mul_le_mul pi_bound hu' ha.le (by norm_num)) hle
        (sqrt_nonneg _) (by positivity)
    rw [angular,pow_succ,Real.sq_sqrt ha.le,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hle']
  have h := setIntegral_ge_of_const_le (μ := volume) (rect_m i)
    (measure_ne_top_of_subset hs isCompact_Icc.measure_lt_top.ne)
    hl ((hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set hs)
  rw [rect_volume] at h
  convert h using 1
  ring

#print axioms patch_lower
end MAIS.CoinLine.Mixed.Geometry.Grid
