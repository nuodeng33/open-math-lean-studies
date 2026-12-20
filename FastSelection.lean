module
public import ComputeSelection
@[expose] public section

/-! Small pilot before the exhaustive search. Two disjoint sign cells are
enough to get some two-sided information at very loose tolerances.
The analytic theorem for the exhaustive algorithm is unchanged.
-/
open Filter MeasureTheory
open scoped NNReal Topology
namespace MAIS.CoinLine.Cert
open Box Mixed

def uniformKey (m : ℕ) (k : ℤ) : Key m := fun _ => (k,k,k,k)
def trials (m : ℕ) : Finset (Key m) :=
  {uniformKey m 5, uniformKey m (-6)}

def screened (m L : ℕ) (b : Bool) (n : ℕ) (H : Box) : Finset (Key m) :=
  (trials m).filter fun p => certify L b n H n (enclosure n p)

def pilot (m L : ℕ) (b : Bool) (n : ℕ) (H V : Box) : ℚ :=
  ∑ p ∈ screened m L b n H, lower n V p

theorem pilot_le {η : ℝ} {v : ℝ≥0} {H V : Box}
    (hv : 0 < (v:ℝ)) (hV : V.Holds v) (hη : 0 < η) (hH : H.Holds η)
    (m L : ℕ) (b : Bool) (n : ℕ) :
    (pilot m L b n H V : ℝ) ≤ (initial m v).real (outcome m L η b) := by
  have hs := score_integrable v n V (screened m L b n H)
  have ht := (integrable_const (μ := initial m v) (1:ℝ)).indicator
    (outcome_measurable m L η b)
  have hm : score v n V (screened m L b n H) ≤
      (outcome m L η b).indicator (fun _ => (1:ℝ)) := by
    intro S
    by_cases h : S ∈ outcome m L η b
    · rw [Set.indicator_of_mem h]
      exact (le_abs_self _).trans (score_norm hv hV _ _ S)
    · rw [Set.indicator_of_notMem h,score_eq,if_neg]
      intro ha
      exact h (certify_sound hη hH (cell_holds (cell_iff.mpr rfl)) (Finset.mem_filter.mp ha).2)
  have hi := integral_mono hs ht hm
  rw [integral_score hv hV,integral_indicator_const _ (outcome_measurable _ _ _ _),
    smul_eq_mul,mul_one] at hi
  simpa [pilot] using hi

def fast (m L : ℕ) (H U : ℕ → Box) (n : ℕ) : Box :=
  if n ≤ 4 then
    let V := (U n).times (U n)
    ⟨pilot m L true n (H n) V,1-pilot m L false n (H n) V⟩
  else bracket m L H U n

variable {m L : ℕ} {v : ℝ≥0} {η : ℝ} {H U : ℕ → Box} {δ : ℚ}

theorem fast_names (hη : 0 < η) (hv : 0 < (v:ℝ)) (hh : Names H η)
    (hu : Names U (Real.sqrt v)) (m L : ℕ) :
    Names (fast m L H U) (target m L η v) := by
  have ho := bracket_names hη hv hh hu m L
  have hV := variance_names hu
  constructor
  · intro n
    unfold fast
    split
    · refine ⟨pilot_le hv (hV.valid n) hη (hh.valid n) m L true n,?_⟩
      have hi := pilot_le hv (hV.valid n) hη (hh.valid n) m L false n
      rw [target_compl] at hi
      simp only [Rat.cast_sub,Rat.cast_one]
      exact le_sub_comm.mp hi
    · exact ho.valid n
  · constructor
    · exact ho.shrinks.1.congr' ((eventually_gt_atTop 4).mono fun n hn => by
        simp only [fast,if_neg (not_le_of_gt hn)])
    · exact ho.shrinks.2.congr' ((eventually_gt_atTop 4).mono fun n hn => by
        simp only [fast,if_neg (not_le_of_gt hn)])

theorem fast_found (hη : 0 < η) (hv : 0 < (v:ℝ)) (hh : Names H η)
    (hu : Names U (Real.sqrt v)) (m L : ℕ) (hδ : 0 < δ) :
    ∃ n, narrow δ (fast m L H U n) = true := by
  have ht := (fast_names hη hv hh hu m L).shrinks
  have hr := ht.2.sub ht.1
  rw [sub_self] at hr
  obtain ⟨n,hn⟩ := (hr.eventually_lt_const (by exact_mod_cast hδ : (0:ℝ) < δ)).exists
  refine ⟨n,decide_eq_true ?_⟩
  exact_mod_cast hn

def computeFast (m L : ℕ) (H U : ℕ → Box) (δ : ℚ)
    (h : ∃ n, narrow δ (fast m L H U n) = true) : Box :=
  fast m L H U (Nat.find h)

theorem computeFast_spec (hη : 0 < η) (hv : 0 < (v:ℝ)) (hh : Names H η)
    (hu : Names U (Real.sqrt v)) (m L : ℕ) (hδ : 0 < δ) :
    let a := computeFast m L H U δ (fast_found hη hv hh hu m L hδ)
    a.r - a.l < δ ∧ ∃ q : ℝ, a.Holds q ∧
      Tendsto (fun n => ((initial m v)
        {S : Net m | 0 < f (run L η S n) (probe L)}).toReal) atTop (𝓝 q) := by
  let h := fast_found hη hv hh hu m L hδ
  exact ⟨of_decide_eq_true (Nat.find_spec h),target m L η v,
    (fast_names hη hv hh hu m L).valid (Nat.find h),target_limit m L hη v⟩

#print axioms computeFast_spec
end MAIS.CoinLine.Cert
