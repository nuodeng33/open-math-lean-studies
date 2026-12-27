module

public import PolygonXC.Two
public import PolygonXC.Bernstein

/-! Finite attainment of the adaptive error on the tangent curve. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace PolygonXC.Dictionary
open StructureCompetition Set Filter
open scoped Topology

variable {n r : ℕ} [NeZero n] {t : Fin n → ℝ}

private theorem coordinate_exact (ht : StrictMono t) (hr : n ≤ r) {j : ℕ} (hj : 1 ≤ j) :
    curveErr t r j = 0 := by
  classical
  let A := fun (i : Fin n) (u : ℝ) ↦ sweep t u i
  have hw : Width A n := by
    refine ⟨fun i k ↦ if i = k then 1 else 0, ?_, ?_⟩
    · intro i k
      dsimp only
      split <;> norm_num
    · intro u
      refine ⟨sweep t u, fun i ↦ (sweep_bounds t u i).1, fun i ↦ ?_⟩
      simp [ite_mul, A]
  obtain ⟨D,y,he⟩ := normalized (A := A)
    (fun i u ↦ (sweep_bounds t u i).2.trans (by norm_num)) (hw.pad hr)
  let S := strategy (n := n) (r := r)
  let T : Finset (Dict n r) := {D}
  have hT : T.Nonempty := ⟨D, Finset.mem_singleton_self D⟩
  have hc := compact_curve t
  have hn := curve_ne ht
  refine le_antisymm ?_ ((W_inf_nonneg S hc hn).trans (W_inf_le_W S hc hn strategy_ne hj))
  refine (W_le_menuErr S hc hn T hT (by simpa [T] using hj)).trans
    ((menuErr_le_iff S hn T hT 0 hc).mpr ?_)
  rintro _ ⟨u, _, rfl⟩
  apply (Finset.inf'_le (f := fun d ↦ strategyErr S d (sweep t u))
    (show D ∈ T from Finset.mem_singleton_self D)).trans
  rw [strategyErr_eq_infDist_S]
  exact (Metric.infDist_zero_of_mem (show sweep t u ∈ S D from ⟨y u,he u⟩)).le

/-- For all strictly increasing samples, the finite-stabilization threshold
is exactly min n 3. The limiting value is always zero at positive width. -/
theorem exact_threshold (hn : 2 ≤ n) (ht : StrictMono t) (hr : 1 ≤ r) :
    curveLimit t r = 0 ∧ Tendsto (curveErr t r) atTop (𝓝 0) ∧
      ((∃ j : ℕ, 1 ≤ j ∧ curveErr t r j = 0) ↔ min n 3 ≤ r) ∧
      (∀ j : ℕ, n-1 ≤ j → min n 3 ≤ r → curveErr t r j = 0) ∧
      (∀ j : ℕ, 1 ≤ j → r < min n 3 → 0 < curveErr t r j) := by
  have above (j : ℕ) (hj : n-1 ≤ j) (hx : min n 3 ≤ r) : curveErr t r j = 0 := by
    rcases le_or_gt n r with h|h
    · exact coordinate_exact ht h (by omega)
    exact width_three_exact hn ht (by omega) hj
  have below (j : ℕ) (hj : 1 ≤ j) (hx : r < min n 3) : 0 < curveErr t r j := by
    rcases (show r = 1 ∨ r = 2 by omega) with h|h
    · rw [h]
      exact width_one_positive hn ht hj
    · rw [h]
      exact width_two_positive (by omega) ht hj
  refine ⟨curve_adaptive ht hr, curve_convergence ht hr, ⟨?_, ?_⟩, above, below⟩
  · rintro ⟨j, hj, h⟩
    exact le_of_not_gt (fun h₁ ↦ (below j hj h₁).ne' h)
  · exact fun h ↦ ⟨n-1, by omega, above _ le_rfl h⟩

end PolygonXC.Dictionary
