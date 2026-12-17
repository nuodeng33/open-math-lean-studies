module

public import MAISO2Radius

@[expose] public section

/-! The output alphabet may include graphs with no models in a fiber.
Zero weight is assigned to those graphs.  The dual bound still tests
every output, and can be averaged over arbitrary private probability spaces. -/
open Set MeasureTheory
open scoped BigOperators Classical ENNReal
namespace MAIS.O2.Radius
noncomputable section
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {K : G → Type} [∀ i, Fintype (K i)]


def wt (C : Family K) (i : G) := if (C i).Nonempty then weight C i else 0
def mass (C : Family K) := ∑ i, wt C i
def active (C : Family K) := ∃ i, (C i).Nonempty
def score (C : Family K) := if active C then 1 - (mass C)⁻¹ else 0

section
omit [MeasurableSpace G] [MeasurableSingletonClass G]

omit [Fintype G] in
theorem wt_nn (C : Family K) (i : G) : 0 ≤ wt C i := by
  unfold wt
  split
  · exact (weight_pos C i).le
  · exact le_rfl

theorem mass_pos {C : Family K} (hn : active C) : 0 < mass C := by
  obtain ⟨i,hi⟩ := hn
  exact Finset.sum_pos' (fun j _ => wt_nn C j)
    ⟨i,Finset.mem_univ _,by simpa [wt,hi] using weight_pos C i⟩

abbrev Risk (K : G → Type) := ∀ i, Table (K i) → ℝ

def Safe (C : Family K) (r : Risk K) :=
  ∀ x y : ∀ i, Table (K i),
    (∀ i, (C i).Nonempty → dist (x i) (y i) = Metric.diam (C i)) →
    (∑ i, wt C i * (2 - (r i (x i) + r i (y i)))) ≤ 2

theorem safe_report (C : Family K) (a : Report K) :
    Safe C (fun i x => cost i x a) := by
  intro x y he
  rw [Finset.sum_eq_single_of_mem a.1 (Finset.mem_univ _)]
  · by_cases h : (C a.1).Nonempty
    · have ht := dist_triangle (x a.1) (a.2 a.1) (y a.1)
      rw [he _ h,dist_comm (x a.1)] at ht
      simp only [cost,if_true,wt,h,weight,inv_mul_eq_div]
      exact (div_le_iff₀ (by linarith [width_le (C a.1)])).mpr (by linarith)
    · norm_num [wt,h]
  · intro i _ hn
    norm_num [cost,Ne.symm hn]

theorem safe_average {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (C : Family K) (g : Ω → Risk K)
    (hg : ∀ a, Safe C (g a)) (hi : ∀ i x, Integrable (fun a => g a i x) μ) :
    Safe C (fun i x => ∫ a, g a i x ∂μ) := by
  intro x y he
  let f := fun i (a : Ω) => wt C i * (2-(g a i (x i) + g a i (y i)))
  have hf (i : G) : Integrable (f i) μ :=
    ((integrable_const (2:ℝ)).sub ((hi i (x i)).add (hi i (y i)))).const_mul _
  have hu : (∑ i, ∫ a, f i a ∂μ) ≤ 2 := by
    rw [← integral_finsetSum _ (fun i _ => hf i)]
    simpa using integral_mono (integrable_finsetSum _ (fun i _ => hf i))
      (integrable_const (2:ℝ)) (fun a => hg a x y he)
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) hu
  intro i _
  unfold f
  rw [integral_const_mul,integral_sub (integrable_const (2:ℝ))
      (show Integrable (fun a => g a i (x i) + g a i (y i)) μ from
        (hi i (x i)).add (hi i (y i))),
    integral_add (hi i (x i)) (hi i (y i))]
  simp

theorem safe_coin {C : Family K} {r s : Risk K} (hr : Safe C r) (hs : Safe C s)
    {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) :
    Safe C (fun i x => (1-p)*r i x+p*s i x) := by
  intro x y he
  have h := add_le_add (mul_le_mul_of_nonneg_left (hr x y he) (sub_nonneg.mpr hp.2))
      (mul_le_mul_of_nonneg_left (hs x y he) hp.1)
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib] at h
  convert h using 1
  · exact Finset.sum_congr rfl (fun _ _ => by ring)
  · ring

def zeroTable (J : Type) : Table J := ⟨0,le_rfl,fun _ => zero_le_one⟩

theorem safe_lower {C : Family K} (hc : ∀ i, IsCompact (C i)) (hn : active C)
    {r : Risk K} (hr : Safe C r) {t : ℝ} (ht : ∀ i, ∀ x ∈ C i, r i x ≤ t) :
    score C ≤ t := by
  have hh (i : G) : ∃ x y : Table (K i),
       (C i).Nonempty → x ∈ C i ∧ y ∈ C i ∧ dist x y = Metric.diam (C i) := by
    by_cases h : (C i).Nonempty
    · obtain ⟨x,hx,y,hy,he⟩ := corners (hc i) h
      exact ⟨x,y,fun _ => ⟨hx,hy,he⟩⟩
    · exact ⟨zeroTable _,zeroTable _,fun hh => (h hh).elim⟩
  choose x y hxy using hh
  have haux : mass C * (2-2*t) ≤ 2 := by
    unfold mass
    rw [Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum ?_) (hr x y (fun i h => (hxy i h).2.2))
    intro i _
    by_cases h : (C i).Nonempty
    · exact mul_le_mul_of_nonneg_left (by linarith [ht i _ (hxy i h).1, ht i _ (hxy i h).2.1])
        (wt_nn C i)
    · simp [wt,h]
  have hz : 1-t ≤ (mass C)⁻¹ := by
    rw [← one_div,le_div_iff₀ (mass_pos hn)]
    linarith
  rw [score,if_pos hn]
  linarith

end

theorem safe_E (C : Family K) (μ : Randomized K) : Safe C (E μ) := by
  letI := μ.property
  exact safe_average μ.val C (fun a i x => cost i x a) (safe_report C) (cost_int μ)

#print axioms safe_E
#print axioms safe_coin
#print axioms safe_lower

end
end MAIS.O2.Radius
