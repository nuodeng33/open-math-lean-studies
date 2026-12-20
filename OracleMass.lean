module
public import GridMass
@[expose] public section

/-! From finite rational sums to the exact probability.
The real-valued score is a proof device, not an input to the algorithm:
a certified cell gets its Gaussian-mass lower bound divided by its true
mass. This score is ≤ 1 and converges to the true indicator almost surely. -/
open Filter MeasureTheory
open scoped NNReal Topology
namespace MAIS.CoinLine.Cert
open Box Mixed
variable {m L n : ℕ} {v : ℝ≥0} {η : ℝ} {V H : Box} {b : Bool} {S : Net m}

def accepted (m L : ℕ) (b : Bool) (n : ℕ) (H : Box) : Finset (Key m) :=
  (grid m n).filter fun p => certify L b n H n (enclosure n p)

def reported (m L : ℕ) (b : Bool) (n : ℕ) (H V : Box) : ℚ :=
  ∑ p ∈ accepted m L b n H, lower n V p

noncomputable def ratio (v : ℝ≥0) (n : ℕ) (V : Box) (p : Key m) : ℝ :=
  (lower n V p : ℝ) / (initial m v).real (cell n p)

noncomputable def score (v : ℝ≥0) (n : ℕ) (V : Box) (P : Finset (Key m)) (S : Net m) : ℝ :=
  ∑ p ∈ P, (cell n p).indicator (fun _ => ratio v n V p) S

theorem score_eq (v : ℝ≥0) (n : ℕ) (V : Box) (P : Finset (Key m)) (S : Net m) :
    score v n V P S = if locate n S ∈ P then ratio v n V (locate n S) else 0 := by
  unfold score
  split
  · next h =>
    rw [Finset.sum_eq_single_of_mem (locate n S) h,
      Set.indicator_of_mem (cell_iff.mpr rfl)]
    intro p _ hp
    exact Set.indicator_of_notMem (fun hm => hp (cell_iff.mp hm).symm) _
  · next h =>
    refine Finset.sum_eq_zero fun p hp => Set.indicator_of_notMem (fun hm => h ?_) _
    exact (cell_iff.mp hm).symm ▸ hp

theorem score_integrable (v : ℝ≥0) (n : ℕ) (V : Box) (P : Finset (Key m)) :
    Integrable (score v n V P) (initial m v) :=
  integrable_finsetSum P fun p _ =>
    (integrable_const (ratio v n V p)).indicator (cell_m n p)

theorem integral_score (hv : 0 < (v:ℝ)) (hV : V.Holds v)
    (n : ℕ) (P : Finset (Key m)) :
    (∫ S, score v n V P S ∂initial m v) = ∑ p ∈ P, (lower n V p : ℝ) := by
  unfold score
  rw [integral_finsetSum P (fun p _ =>
    (integrable_const (ratio v n V p)).indicator (cell_m n p))]
  apply Finset.sum_congr rfl
  intro p _
  rw [integral_indicator_const _ (cell_m n p),smul_eq_mul,ratio]
  by_cases hz : (initial m v).real (cell n p) = 0
  · have he := le_antisymm ((lower_le hv hV n p).trans_eq hz) (lower_nonneg n V p)
    simp [he]
  · exact mul_div_cancel₀ _ hz

theorem score_norm (hv : 0 < (v:ℝ)) (hV : V.Holds v) (n : ℕ) (P : Finset (Key m)) (S : Net m) :
    ‖score v n V P S‖ ≤ 1 := by
  rw [score_eq]
  split
  · rw [ratio,Real.norm_of_nonneg (div_nonneg (lower_nonneg _ _ _) measureReal_nonneg)]
    exact div_le_one_of_le₀ (lower_le hv hV _ _) measureReal_nonneg
  · simp

theorem accepted_sound (hη : 0 < η) (hH : H.Holds η)
    (ha : locate n S ∈ accepted m L b n H) : S ∈ outcome m L η b := by
  have hc := (Finset.mem_filter.mp ha).2
  exact certify_sound hη hH (cell_holds (cell_iff.mpr rfl)) hc

theorem reported_le (hv : 0 < (v:ℝ)) (hV : V.Holds v) (hη : 0 < η) (hH : H.Holds η)
    (m L : ℕ) (b : Bool) (n : ℕ) :
    (reported m L b n H V : ℝ) ≤ (initial m v).real (outcome m L η b) := by
  have hs := score_integrable v n V (accepted m L b n H)
  have ht := (integrable_const (μ := initial m v) (1:ℝ)).indicator
    (outcome_measurable m L η b)
  have hm : score v n V (accepted m L b n H) ≤
      (outcome m L η b).indicator (fun _ => (1:ℝ)) := by
    intro S
    by_cases h : S ∈ outcome m L η b
    · rw [Set.indicator_of_mem h]
      exact (le_abs_self _).trans (score_norm hv hV _ _ S)
    · rw [Set.indicator_of_notMem h,score_eq,
        if_neg (fun ha => h (accepted_sound hη hH ha))]
  have hi := integral_mono hs ht hm
  rw [integral_score hv hV,integral_indicator_const _ (outcome_measurable _ _ _ _),
    smul_eq_mul,mul_one] at hi
  simpa [reported] using hi

theorem score_limit {V H : ℕ → Box}
    (hv : 0 < (v:ℝ)) (hV : ∀ n, (V n).Holds v) (hT : Narrows V v)
    (hη : 0 < η) (hH : ∀ n, (H n).Holds η) (hU : Narrows H η)
    (m L : ℕ) (b : Bool) :
    ∀ᵐ S ∂initial m v,
      Tendsto (fun n => score v n (V n) (accepted m L b n (H n)) S) atTop
        (𝓝 ((outcome m L η b).indicator (fun _ => (1:ℝ)) S)) := by
  filter_upwards [certify_eventual hη (by exact_mod_cast hv.ne' : v ≠ 0) m L b hU hH] with S hs
  by_cases h : S ∈ outcome m L η b
  · rw [Set.indicator_of_mem h]
    have hc := hs h _ (enclosure_limit S) (Eventually.of_forall fun _ => cell_holds (cell_iff.mpr rfl))
    refine (cell_ratio hv hV hT S).congr' ?_
    filter_upwards [hc,locate_eventual S] with n hn hg
    rw [score_eq,if_pos (show locate n S ∈ accepted m L b n (H n)
      from Finset.mem_filter.mpr ⟨hg,hn⟩)]
    rfl
  · rw [Set.indicator_of_notMem h]
    refine tendsto_const_nhds.congr (fun n => ?_)
    rw [score_eq,if_neg (fun ha => h (accepted_sound hη (hH n) ha))]

theorem reported_limit {V H : ℕ → Box}
    (hv : 0 < (v:ℝ)) (hV : ∀ n, (V n).Holds v) (hT : Narrows V v)
    (hη : 0 < η) (hH : ∀ n, (H n).Holds η) (hU : Narrows H η)
    (m L : ℕ) (b : Bool) :
    Tendsto (fun n => (reported m L b n (H n) (V n) : ℝ)) atTop
      (𝓝 ((initial m v).real (outcome m L η b))) := by
  have h := tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun n => (score_integrable v n (V n) (accepted m L b n (H n))).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ (score_norm hv (hV n) _ _))
    (score_limit hv hV hT hη hH hU m L b)
  rw [integral_indicator_const _ (outcome_measurable _ _ _ _),smul_eq_mul,mul_one] at h
  refine h.congr fun n => ?_
  rw [integral_score hv (hV n),reported,Rat.cast_sum]

#print axioms reported_le
#print axioms reported_limit
end MAIS.CoinLine.Cert
