module

public import RationalDensity

@[expose] public section

/-! Half-open dyadic partition on one coordinate. Executable cell masses
are lower bounds whose **relative** errors tend to zero at every point.
Physical coordinates avoid an irrational standardization. -/
open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology
namespace MAIS.CoinLine.Cert
open Box Mixed

def width (n : ℕ) : ℚ := 1 / 2^n
def tile (n : ℕ) (k : ℤ) : Box := ⟨(k:ℚ)/2^n, ((k:ℚ)+1)/2^n⟩
def window (n : ℕ) : Finset ℤ := Finset.Ico (-(2:ℤ)^n*n) (2^n*n)
def piece (n : ℕ) (k : ℤ) := Set.Ico ((tile n k).l : ℝ) ((tile n k).r : ℝ)
noncomputable def tag (n : ℕ) (x : ℝ) : ℤ := ⌊x*2^n⌋

variable {x : ℝ} {k : ℤ} {n : ℕ} {v : ℝ≥0} {V : Box}

theorem width_pos (n : ℕ) : 0 < (width n : ℝ) := by
  unfold width
  push_cast
  positivity

theorem width_limit : Tendsto (fun n => (width n : ℝ)) atTop (𝓝 0) := by
  have ht := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).inv_tendsto_atTop
  change Tendsto (fun n : ℕ => ((2 : ℝ)^n)⁻¹) atTop (𝓝 0) at ht
  simpa [width] using ht

theorem tile_sub (n : ℕ) (k : ℤ) :
    ((tile n k).r : ℝ) - (tile n k).l = width n := by
  simp only [tile,width]
  push_cast
  ring

theorem piece_iff : x ∈ piece n k ↔ tag n x = k := by
  simp only [piece,tile,Set.mem_Ico,tag,Int.floor_eq_iff]
  push_cast
  rw [div_le_iff₀ (by positivity), lt_div_iff₀ (by positivity)]

theorem piece_holds (h : x ∈ piece n k) : (tile n k).Holds x :=
  ⟨h.1,h.2.le⟩

theorem tile_limit (x : ℝ) : Narrows (fun n => tile n (tag n x)) x := by
  have h (n : ℕ) := piece_holds (n := n) (x := x) (piece_iff.mpr rfl)
  have ha : Tendsto (fun n => ((tile n (tag n x)).l:ℝ)) atTop (𝓝 x) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun n => x - (width n:ℝ)) (h := fun _ => x)
      (by simpa using width_limit.const_sub x) tendsto_const_nhds
      (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => (h n).1)
    linarith only [(h n).2,tile_sub n (tag n x)]
  refine ⟨ha,?_⟩
  have hb := ha.add width_limit
  rw [add_zero] at hb
  exact hb.congr (fun n => by linarith only [tile_sub n (tag n x)])

theorem window_eventual (x : ℝ) : ∀ᶠ n in atTop, tag n x ∈ window n := by
  filter_upwards [((tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop |x|))]
    with n hn
  have hx := abs_lt.mp hn
  unfold window tag
  rw [Finset.mem_Ico,Int.le_floor,Int.floor_lt]
  push_cast
  constructor
  · simpa only [neg_mul,mul_neg,mul_comm] using mul_le_mul_of_nonneg_right hx.1.le
      (by positivity : 0 ≤ (2:ℝ)^n)
  · simpa only [mul_comm] using mul_lt_mul_of_pos_right hx.2 (by positivity : 0 < (2:ℝ)^n)

def tileLo (n : ℕ) (V : Box) (k : ℤ) : ℚ := width n * dLo n V (tile n k)
noncomputable def tileMass (v : ℝ≥0) (n : ℕ) (k : ℤ) : ℝ := (γ v).real (piece n k)
noncomputable def closest (a : Box) : ℝ := max 0 (max (a.l:ℝ) (-(a.r:ℝ)))

theorem closest_le {a : Box} (hx : a.Holds x) : closest a ≤ |x| :=
  max_le (abs_nonneg _) (max_le (hx.1.trans (le_abs_self _))
    ((neg_le_neg hx.2).trans (neg_le_abs _)))

theorem closest_limit {U : ℕ → Box} (hu : Narrows U x) :
    Tendsto (fun n => closest (U n)) atTop (𝓝 |x|) := by
  have h := tendsto_const_nhds (x := (0:ℝ)) |>.max (hu.1.max hu.2.neg)
  rwa [← abs_eq_max_neg, max_eq_right (abs_nonneg x)] at h

theorem tileLo_nonneg (n : ℕ) (V : Box) (k : ℤ) : 0 ≤ (tileLo n V k : ℝ) := by
  rw [tileLo,Rat.cast_mul]
  exact mul_nonneg (width_pos n).le (dLo_nonneg _ _ _)

theorem tile_bounds (hv : 0 < (v:ℝ)) (hV : V.Holds v) (n : ℕ) (k : ℤ) :
    (tileLo n V k : ℝ) ≤ tileMass v n k ∧
      tileMass v n k ≤ (width n : ℝ)*gaussianPDFReal 0 v (closest (tile n k)) := by
  have hv' : v ≠ 0 := by exact_mod_cast hv.ne'
  rw [tileMass,measureReal_def,gaussianReal_apply_eq_integral _ hv',
      ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _)),tileLo,Rat.cast_mul]
  have hsize : volume.real (piece n k) = width n := by
    exact (Real.volume_real_Ico_of_le (sub_nonneg.mp ((width_pos n).le.trans_eq
      (tile_sub n k).symm))).trans (tile_sub _ _)
  have hc (z : ℝ) : IntegrableOn (fun _ : ℝ => z) (piece n k) :=
    integrableOn_const (by unfold piece; simp)
  have hC (z : ℝ) : (∫ _ in piece n k, z) = (width n:ℝ) * z := by
    rw [setIntegral_const,hsize,smul_eq_mul]
  constructor
  · rw [← hC]
    exact setIntegral_mono_on (hc _) (integrable_gaussianPDFReal _ _).integrableOn
      measurableSet_Ico (fun _ h => dLo_le _ hV (piece_holds h))
  · rw [← hC]
    refine setIntegral_mono_on (integrable_gaussianPDFReal _ _).integrableOn (hc _)
      measurableSet_Ico (fun t ht => ?_)
    rw [gaussianPDFReal,gaussianPDFReal,sub_zero,sub_zero]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply neg_le_neg
    have hC : 0 ≤ closest (tile n k) := by
      unfold closest
      exact le_max_left _ _
    calc
      closest (tile n k)^2 ≤ |t|^2 := pow_le_pow_left₀ hC (closest_le (piece_holds ht)) 2
      _ = t^2 := sq_abs t

theorem average_limit {V : ℕ → Box} (hv : 0 < (v:ℝ))
    (hV : ∀ n, (V n).Holds v) (hT : Narrows V v) (x : ℝ) :
    Tendsto (fun n => tileMass v n (tag n x) / (width n : ℝ)) atTop
      (𝓝 (gaussianPDFReal 0 v x)) := by
  have hp : Continuous (gaussianPDFReal 0 v) := by
    unfold gaussianPDFReal
    fun_prop
  have he : gaussianPDFReal 0 v |x| = gaussianPDFReal 0 v x := by
    simp [gaussianPDFReal]
  have ht := (hp.tendsto _).comp (closest_limit (tile_limit x))
  rw [he] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (dLo_limit hv hT (tile_limit x)) ht
    (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ?_)
  · rw [le_div_iff₀ (width_pos n),mul_comm]
    simpa only [tileLo, Rat.cast_mul] using (tile_bounds hv (hV n) n (tag n x)).1
  · rw [div_le_iff₀ (width_pos n),mul_comm]
    exact (tile_bounds hv (hV n) n (tag n x)).2

theorem tile_ratio {V : ℕ → Box} (hv : 0 < (v:ℝ))
    (hV : ∀ n, (V n).Holds v) (hT : Narrows V v) (x : ℝ) :
    Tendsto (fun n => (tileLo n (V n) (tag n x) : ℝ) / tileMass v n (tag n x))
      atTop (𝓝 1) := by
  have hp := gaussianPDFReal_pos 0 v x (by exact_mod_cast hv.ne')
  have h := (dLo_limit hv hT (tile_limit x)).div (average_limit hv hV hT x) hp.ne'
  rw [div_self hp.ne'] at h
  refine h.congr (fun n => ?_)
  rw [Pi.div_apply,tileLo,Rat.cast_mul,div_div_eq_mul_div,mul_comm]

#print axioms tile_bounds
#print axioms tile_ratio
end MAIS.CoinLine.Cert
