module

public import StructureCompetition.Spacing.Oscillation

/-!
# Exact optimality and failure of the converse

The first interval has scaled length 1/N. Its cost has subsequential
limits 0 and 1 even though the entire menu is an exact minimizer with
cost 2 at every size N≥2.
-/

@[expose] public section

namespace StructureCompetition.Spacing

open Filter Topology Set MeasureTheory

namespace Oscillation

variable {N : ℕ}

private lemma grid_step_bound (hN : 2 ≤ N) {x y : ℝ} (hx : x ∈ integerGrid (N^2))
    (hy : y ∈ integerGrid (N^2)) (h : (N:ℝ)*(y-x) < 1) :
    (N:ℝ)^2 * (y-x) ≤ (N:ℝ)-1 := by
  obtain ⟨i, _, rfl⟩ := mem_integerGrid.mp hx
  obtain ⟨j, _, rfl⟩ := mem_integerGrid.mp hy
  have hp : (0:ℝ) < N := by positivity
  have he : (N:ℝ)^2 * ((j:ℝ)/((N^2:ℕ):ℝ) - (i:ℝ)/((N^2:ℕ):ℝ)) = (j:ℝ)-i := by
    push_cast
    rw [← sub_div, mul_div_cancel₀ _ (by positivity)]
  have h₁ : (j:ℝ) < i + (N:ℝ) := by linarith [mul_lt_mul_of_pos_left h hp]
  have h₂ : j + 1 ≤ i + N := by exact_mod_cast h₁
  have h₃ : (j:ℝ) + 1 ≤ i + (N:ℝ) := by exact_mod_cast h₂
  rw [he]
  linarith

theorem value_ge (hN : 2 ≤ N) (M : Menu) (hm : exampleProblem.Valid N M) :
    2 ≤ exampleProblem.value N M := by
  by_contra! h
  have hed (i : ℕ) (hi : i ≤ M.r) :
      (N:ℝ)^2 * (M.node (i+1) - M.node i) ≤ (N:ℝ)-1 := by
    apply grid_step_bound hN (hm.2.2 i (by omega)) (hm.2.2 _ (by omega))
    have he : 2*(N:ℝ)*(M.node (i+1)-M.node i) < 2 :=
      (le_max_left _ (floorCost N)).trans_lt ((exampleProblem.edgeCost_le N M hi).trans_lt h)
    linarith
  have hsum (i : ℕ) (hi : i ≤ M.r+1) :
      (N:ℝ)^2 * M.node i ≤ (i:ℝ) * ((N:ℝ)-1) := by
    induction i with
    | zero => rw [M.left]; simp
    | succ i ih =>
      push_cast
      linarith [ih (by omega), hed i (by omega)]
  have htotal := hsum (M.r+1) le_rfl
  rw [M.right, Nat.cast_add, Nat.cast_one] at htotal
  have hr : (M.r:ℝ) ≤ N := by exact_mod_cast (show M.r ≤ N from hm.2.1)
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  linarith [mul_le_mul_of_nonneg_right hr (by linarith : (0:ℝ) ≤ N-1)]

theorem witness_optimal (hN : 2 ≤ N) :
    exampleProblem.value N (witness N hN) = 2 ∧ exampleProblem.optimum N = 2 := by
  obtain ⟨M, hm, he⟩ := exampleProblem.exists_optimal N ⟨_, witness_valid hN⟩
  exact ⟨le_antisymm (witness_le hN) (value_ge hN _ (witness_valid hN)),
    le_antisymm ((exampleProblem.optimum_le N _ (witness_valid hN)).trans (witness_le hN))
      ((value_ge hN M hm).trans_eq he)⟩

lemma first_edge (hN : 2 ≤ N) :
    exampleProblem.Edge N (true, false) 0 (1/(N:ℝ)^2) ∧ 0 < 1/(N:ℝ)^2 := by
  have hn : N ≠ 0 := by omega
  refine ⟨⟨witness N hN, witness_valid hN, 0, Nat.zero_le _, ?_, rfl, rfl⟩, by positivity⟩
  change role N 0 = (true, false)
  simp [role, Ne.symm hn]

noncomputable def firstCost (N : ℕ) :=
  exampleProblem.cost N (true, false) 0 (1/(N:ℝ)^2)

lemma first_cost_eq (hN : 2 ≤ N) :
    firstCost N = if Even N then 2/(N:ℝ) else 1 := by
  have h : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hp : (0:ℝ) < N := by linarith
  change max (2*(N:ℝ)*(1/(N:ℝ)^2 - 0)) (floorCost N) = _
  rw [sub_zero, show 2*(N:ℝ)*(1/(N:ℝ)^2) = 2/(N:ℝ) from by field_simp]
  unfold floorCost
  split
  · exact max_eq_left (by positivity)
  · exact max_eq_right ((div_le_one hp).mpr h)

lemma first_scaled_tendsto :
    Tendsto (fun i : ℕ => ((i+2:ℕ):ℝ)*(1/((i+2:ℕ):ℝ)^2-0)) atTop (𝓝 0) := by
  have hg : Tendsto (fun i : ℕ => ((i+2:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun i : ℕ => show i ≤ i+2 by omega) tendsto_id)
  apply ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hg).congr'
  refine Eventually.of_forall fun i => ?_
  dsimp only
  rw [sub_zero]
  field_simp

theorem first_cost_not_convergent (u : ℝ) :
    ¬ Tendsto (fun i : ℕ => firstCost (i+2)) atTop (𝓝 u) := by
  intro h
  have he : Tendsto (fun i : ℕ => 2*i) atTop atTop :=
    tendsto_atTop_mono (fun i => show i ≤ 2*i by omega) tendsto_id
  have ho : Tendsto (fun i : ℕ => 2*i+1) atTop atTop :=
    tendsto_atTop_mono (fun i => show i ≤ 2*i+1 by omega) tendsto_id
  have hg : Tendsto (fun i : ℕ => ((2*i+2:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun i : ℕ => show i ≤ 2*i+2 by omega) tendsto_id)
  have h₀ : Tendsto (fun i : ℕ => firstCost (2*i+2)) atTop (𝓝 0) := by
    apply ((tendsto_const_nhds (x := (2:ℝ))).div_atTop hg).congr'
    refine Eventually.of_forall fun i => ?_
    dsimp only
    rw [first_cost_eq (by omega), ite_eq_left (show Even (2*i+2) from ⟨i+1, by omega⟩)]
  have h₁ : Tendsto (fun i : ℕ => firstCost (2*i+1+2)) atTop (𝓝 1) := by
    apply (tendsto_const_nhds (x := (1:ℝ))).congr'
    refine Eventually.of_forall fun i => ?_
    dsimp only
    rw [first_cost_eq (by omega), ite_eq_right (show ¬ Even (2*i+1+2) by rintro ⟨j, hj⟩; omega)]
  exact zero_ne_one ((tendsto_nhds_unique h₀ (h.comp he)).trans
    (tendsto_nhds_unique (h.comp ho) h₁))

theorem no_sequential_law (L : ℝ → ℝ → ℝ) : ¬ SequentialLaw exampleProblem L := by
  intro h
  have hs : StrictMono (fun i : ℕ => i+2) := fun _ _ hi => Nat.add_lt_add_right hi 2
  exact first_cost_not_convergent (L 0 0)
    (h (true, false) _ hs (fun _ => 0) (fun i => 1/((i+2:ℕ):ℝ)^2)
      (fun _ => first_edge (by omega)) 0 0 tendsto_const_nhds first_scaled_tendsto)

/-- Conditions 1–3 and an exact optimal menu at each N≥2 do not force
convergence of individual short-edge costs. -/
theorem threshold_not_sequential :
    BoundedMenus exampleProblem ∧ Assumptions exampleProblem 1 half ∧
    (∀ N (hN : 2 ≤ N), exampleProblem.Valid N (witness N hN) ∧
      exampleProblem.value N (witness N hN) = exampleProblem.optimum N ∧
      exampleProblem.optimum N = 2) ∧
    ¬ ∃ L : ℝ → ℝ → ℝ, SequentialLaw exampleProblem L := by
  refine ⟨assumptions.boundedMenus, assumptions, fun N hN => ?_, ?_⟩
  · obtain ⟨hv, ho⟩ := witness_optimal hN
    exact ⟨witness_valid hN, hv.trans ho.symm, ho⟩
  · exact fun ⟨L, h⟩ => no_sequential_law L h

end Oscillation

end StructureCompetition.Spacing
