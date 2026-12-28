module

public import StructureCompetition.Spacing.Confinement

/-!
# A threshold law with oscillating short-edge costs

The fixed upper threshold c₀=1 hides oscillations below it. All
hypotheses of the main theorem hold with G(c,x)=c/2. The short first
edge of an exactly optimal menu will witness the failure of necessity.
-/

@[expose] public section

namespace StructureCompetition.Spacing

open Filter Topology Set MeasureTheory

namespace Oscillation

noncomputable def floorCost (N : ℕ) : ℝ := if Even N then 0 else 1

noncomputable def exampleProblem : Problem where
  k := id
  grid := fun N => integerGrid (N^2)
  cost := fun N _ x y => max (2*(N:ℝ)*(y-x)) (floorCost N)

noncomputable def half (c _ : ℝ) : ℝ := c / 2

lemma total_half (c : ℝ) : total (half c) = 2/c := by
  simp [total, cumulative, half, intervalIntegral.integral_const, inv_div]

lemma half_family : Family 1 half := by
  refine ⟨fun c hc _ _ => by unfold half; linarith, ?_, ?_, ?_, ?_, ?_⟩
  · exact (continuous_fst.div_const (2:ℝ)).continuousOn
  · intro x hx a _ b _ h
    exact div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 2)
  · intro a ha b _ h
    change total (half b) < total (half a)
    rw [total_half, total_half]
    exact div_lt_div_of_pos_left (by norm_num) (zero_lt_one.trans ha) h
  · exact ⟨3/2, by norm_num, by rw [total_half]; norm_num⟩
  · exact ⟨4, by norm_num, by rw [total_half]; norm_num⟩

lemma grid_fine : Fine exampleProblem := by
  have hp : ∀ᶠ N : ℕ in atTop, 0 < N := eventually_gt_atTop 0
  refine Fine.of_integer (fun N => N^2) tendsto_id hp (hp.mono fun N h => by positivity)
    (Eventually.of_forall fun _ => rfl) ?_
  have h : Tendsto (fun N : ℕ => (1:ℝ)/N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply h.congr'
  filter_upwards [hp] with N hN
  change 1 / (N:ℝ) = (N:ℝ) / ((N^2 : ℕ):ℝ)
  push_cast
  field_simp

lemma confined : Confined exampleProblem := by
  intro c
  refine ⟨max 1 (c/2), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    Eventually.of_forall fun N M _ hv i hi => ?_⟩
  have h : 2*(N:ℝ)*(M.node (i+1) - M.node i) ≤ c :=
    (le_max_left _ (floorCost N)).trans ((exampleProblem.edgeCost_le N M hi).trans hv)
  apply le_max_of_le_right
  change (N:ℝ)*_ ≤ c/2
  linarith

lemma cost_iff (N : ℕ) (s : Role) (x y : ℝ) {c : ℝ} (hc : 1 < c) :
    exampleProblem.cost N s x y ≤ c ↔ (N:ℝ)*(y-x) ≤ c/2 := by
  have hfloor : floorCost N ≤ 1 := by unfold floorCost; split <;> norm_num
  change max (2*(N:ℝ)*(y-x)) (floorCost N) ≤ c ↔ _
  rw [max_le_iff, and_iff_left (hfloor.trans hc.le)]
  constructor <;> intro h <;> linarith

theorem assumptions : Assumptions exampleProblem 1 half := by
  refine ⟨grid_fine, confined, half_family, fun c hc _ _ ε hε =>
    Eventually.of_forall fun N s x y _ _ _ z _ => ?_⟩
  rw [cost_iff N s x y hc]
  change ((N:ℝ)*(y-x) ≤ c/2 → (N:ℝ)*(y-x) ≤ c/2+ε) ∧
    ((N:ℝ)*(y-x) ≤ c/2-ε → (N:ℝ)*(y-x) ≤ c/2)
  constructor <;> intro h <;> linarith

lemma level : IsLevel 1 half 2 := ⟨by norm_num, by rw [total_half]; norm_num⟩

theorem optimum_tendsto : Tendsto exampleProblem.optimum atTop (𝓝 2) :=
  assumptions.optimum_tendsto level

noncomputable def points (N : ℕ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1 / (N:ℝ)^2
  | j+2 => ((j:ℝ)+1) / (N:ℝ)

variable {N : ℕ}

lemma points_last (hN : 2 ≤ N) : points N (N+1) = 1 := by
  cases N with
  | zero => exact (Nat.not_succ_le_zero _ hN).elim
  | succ N =>
    rw [points, Nat.cast_succ, div_self (by positivity)]

lemma points_step (hN : 2 ≤ N) (i : ℕ) :
    points N i < points N (i+1) ∧
      (N:ℝ)*(points N (i+1) - points N i) ≤ 1 := by
  have h : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hp : (0:ℝ) < N := by linarith
  obtain _|_|j := i
  · simp only [points, sub_zero]
    refine ⟨by positivity, ?_⟩
    field_simp
    linarith
  · simp only [points, Nat.cast_zero, zero_add]
    constructor
    · exact one_div_lt_one_div_of_lt hp (by nlinarith)
    · have he : (N:ℝ) * (1 / (N:ℝ) - 1 / (N:ℝ)^2) = 1 - 1/(N:ℝ) := by
        field_simp
      rw [he]
      exact sub_le_self _ (by positivity)
  · rw [points, points, Nat.cast_succ]
    refine ⟨(div_lt_div_iff_of_pos_right hp).mpr (by linarith), ?_⟩
    rw [← sub_div, mul_div_cancel₀ _ hp.ne']
    linarith

lemma points_on_grid (hN : 2 ≤ N) {i : ℕ} (hi : i ≤ N+1) :
    points N i ∈ integerGrid (N^2) := by
  have hp : (0:ℝ) < N := by positivity
  rw [mem_integerGrid]
  obtain _|_|j := i
  · exact ⟨0, Nat.zero_le _, by simp [points]⟩
  · exact ⟨1, by nlinarith, by simp [points]⟩
  · refine ⟨(j+1)*N, ?_, ?_⟩
    · rw [sq]
      exact Nat.mul_le_mul_right _ (by omega)
    · rw [points]
      push_cast
      field_simp

noncomputable def witness (N : ℕ) (hN : 2 ≤ N) : Menu where
  r := N
  node := points N
  left := rfl
  right := points_last hN
  ordered := fun i _ => (points_step hN i).1.le
  strict := fun i _ _ => (points_step hN i).1

lemma witness_valid (hN : 2 ≤ N) : exampleProblem.Valid N (witness N hN) :=
  ⟨by change 1 ≤ N; omega, le_rfl, fun _ hi => points_on_grid hN hi⟩

lemma witness_le (hN : 2 ≤ N) : exampleProblem.value N (witness N hN) ≤ 2 := by
  apply (exampleProblem.value_le_iff N _ 2).mpr
  intro i _
  apply (cost_iff N _ _ _ (by norm_num : (1:ℝ) < 2)).mpr
  norm_num
  exact (points_step hN i).2

end Oscillation

end StructureCompetition.Spacing
