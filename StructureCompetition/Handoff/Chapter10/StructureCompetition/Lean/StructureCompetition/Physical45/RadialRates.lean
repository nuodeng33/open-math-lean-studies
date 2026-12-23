module

public import StructureCompetition.Physical45.AllRawWeights

/-! Separate the radii of ten colliding shapes by one first-order motion. -/
@[expose] public section
namespace StructureCompetition.Physical45.Radial
open Set Filter Topology Transition45
noncomputable section

variable {s : Fin 10 → ℝ → Normal} {v : Fin 10 → Shape}

lemma radius_limit {p : ℝ → Shape} {d : Shape} (hp : p 0 = centralShape)
    (hd : HasDerivAt p d 0) :
    Tendsto (fun t => dist (p t) centralShape / t) (𝓝[>] (0 : ℝ)) (𝓝 ‖d‖) := by
  have ht := hasDerivAt_iff_tendsto_slope_zero.mp hd
  have hr := ht.norm.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝[≠] 0 from
    nhdsWithin_mono _ (fun _ h => ne_of_gt h))
  refine hr.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (h : 0 < t)
  simp only [zero_add,hp,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos h,dist_eq_norm,
    div_eq_inv_mul]

lemma ordered_radii (hp : ∀ i, (s i 0).1 = centralShape)
    (hd : ∀ i, HasDerivAt (fun t => (s i t).1) (v i) 0)
    (hv : StrictMono fun i => ‖v i‖) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), StrictMono (fun i => dist (s i t).1 centralShape) := by
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i j : Fin 10, i < j →
      dist (s i t).1 centralShape < dist (s j t).1 centralShape := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i < j
    · have lt := (radius_limit (hp i) (hd i)).eventually_lt (radius_limit (hp j) (hd j))
        (hv hij)
      filter_upwards [lt,self_mem_nhdsWithin] with t h (pos : 0 < t)
      exact fun _ => (div_lt_div_iff_of_pos_right pos).mp h
    exact Eventually.of_forall fun _ h => (hij h).elim
  exact ht.mono fun _ h _ _ ij => h _ _ ij

lemma radial_cut {r : Fin 10 → ℝ} (h : StrictMono r) (p : ∀ i, 0 < r i) (m : Fin 11) :
    ∃ d > (0:ℝ), ∀ i : Fin 10, (i.val < m.val → r i < d) ∧ (m.val ≤ i.val → d < r i) := by
  by_cases z : m.val = 0
  · obtain ⟨d,hd,lt⟩ := exists_between (p 0)
    exact ⟨d,hd,fun i => ⟨by omega,fun _ => lt.trans_le (h.monotone (Fin.zero_le i))⟩⟩
  let lo : Fin 10 := ⟨m.val-1, by omega⟩
  by_cases e : m.val = 10
  · obtain ⟨d,hd⟩ := exists_gt (r lo)
    exact ⟨d,(p lo).trans hd,fun i => ⟨fun _ =>
      (h.monotone (show i ≤ lo by simp only [Fin.le_def,lo]; omega)).trans_lt hd,by omega⟩⟩
  let hi : Fin 10 := ⟨m.val,by omega⟩
  obtain ⟨d,hd,lt⟩ := exists_between (h (show lo < hi by simp only [Fin.lt_def,lo,hi]; omega))
  exact ⟨d,(p lo).trans hd,fun i => ⟨fun _ =>
    (h.monotone (show i ≤ lo by simp only [Fin.le_def,lo]; omega)).trans_lt hd,
    fun le => lt.trans_le (h.monotone (show hi ≤ i from le))⟩⟩

end
end StructureCompetition.Physical45.Radial
