module

public import StructureCompetition.SharedReadout.MeasurableMesh

/-!
# Unconditional leading constant and distribution

This strengthens SHARED-READOUT.md §2. The geometric hypotheses are
exact incidence through the common subspace, positive one-space width
and a two-dimensional orthogonal complement. No further regularity of
the set of admissible spaces is assumed.
-/

@[expose] public section
namespace StructureCompetition.SharedReadout
open Real Set Filter Topology MeasureTheory
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (F : SharedFamily E)

theorem universal_upper {b : ℝ} (hb : mass (density F) π / 2 < b) :
    ∀ᶠ k : ℕ in atTop, (k:ℝ) * width F.W F.A k < b := by
  obtain ⟨a,ha,hab⟩ := exists_between hb
  have hm := measurable_mesh F.pos (density_locally_integrable F) (density_le_one F)
    (envelope_continuous F) (envelope_lower F) (envelope_le_density F) (envelope_mass F) ha
  filter_upwards [hm,eventually_gt_atTop 0] with k h hk
  obtain ⟨c,hc,hq⟩ := h
  have hp := (half_pos (density_mass_pos F)).trans ha
  have hw := width_of_mesh F hk c hc (by positivity) hq
  rw [le_div_iff₀ (by positivity),mul_comm] at hw
  exact hw.trans_lt hab

theorem universal_limit :
    Tendsto (fun k : ℕ => (k:ℝ) * width F.W F.A k) atTop
      (𝓝 ((∫ t in (0:ℝ)..π, density F t) / 2)) :=
  tendsto_order.mpr ⟨fun _ h => leading_lower F h,fun _ h => universal_upper F h⟩

theorem total_invariant (G : SharedFamily E) (hW : F.W = G.W) (hA : F.A = G.A) :
    mass (density F) π = mass (density G) π := by
  have hf := universal_limit F
  rw [hW,hA] at hf
  have he : mass (density F) π / 2 = mass (density G) π / 2 :=
    tendsto_nhds_unique hf (universal_limit G)
  linarith

variable {T : ∀ k : ℕ, Fin k → Space E} {c : ∀ k : ℕ, Fin k → ℝ}

theorem optimal_iff :
    optimalRatio F T ↔ optimalScale F T := by
  have hm : Tendsto (fun k : ℕ => (k:ℝ) * width F.W F.A k) atTop
      (𝓝 (mass (density F) π / 2)) := universal_limit F
  constructor
  · intro h
    have ht := hm.mul h
    rw [mul_one] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hp := width_pos (family_exists F.through) hk F.pos
    field_simp
  · intro h
    have hp := (half_pos (density_mass_pos F)).ne'
    have ht := Tendsto.div h hm hp
    rw [div_self hp] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    exact mul_div_mul_left _ _ (by positivity : (k:ℝ) ≠ 0)

/-- Every position may independently choose any minimizing angle.
The theorem includes limits of admissible spaces. -/
theorem universal_distribution (hT : ∀ k i, T k i ∈ grass F.A)
    (hc : ∀ k i, closest F.frame (T k i) (c k i)) (ho : optimalRatio F T) :
    Tendsto (fun k => empiricalProbability (c k)) atTop (𝓝 (angularProbability F)) :=
  weak_from_scale F hT hc ((optimal_iff F).mp ho)

theorem actual_distribution (hT : ∀ k i, T k i ∈ F.A)
    (hc : ∀ k i, closest F.frame (T k i) (c k i)) (ho : optimalRatio F T) :
    Tendsto (fun k => empiricalProbability (c k)) atTop (𝓝 (angularProbability F)) :=
  universal_distribution F (fun k i => subset_grass _ (hT k i)) hc ho

/-- Existence of asymptotically optimal lists uses only original
family members, even when no exact optimizer belongs to that family. -/
theorem actual_optimal_exists :
    ∃ T : ∀ k : ℕ, Fin k → Space E, (∀ k i, T k i ∈ F.A) ∧ optimalRatio F T := by
  have he (k : ℕ) : ∃ U : Fin k → F.A, 0 < k →
      worst F.W (fun i => (U i).val) ≤ width F.W F.A k + 1/(k:ℝ)^2 := by
    by_cases hk : 0 < k
    · obtain ⟨U,hU⟩ := near_optimal_list F.W (family_exists F.through) hk
        (show 0 < 1/(k:ℝ)^2 by positivity)
      exact ⟨U,fun _ => hU⟩
    · obtain ⟨S,hS⟩ := family_exists F.through
      exact ⟨fun _ => ⟨S,hS⟩,fun h => (hk h).elim⟩
  choose U hU using he
  refine ⟨fun k i => (U k i).val,fun k i => (U k i).property,(optimal_iff F).mpr ?_⟩
  have hm := universal_limit F
  have hsmall : Tendsto (fun k : ℕ => 1/(k:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht := hm.add hsmall
  rw [add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hm ht (Eventually.of_forall ?_) ?_
  · intro k
    exact mul_le_mul_of_nonneg_left (width_le_worst F.W (U k)) (Nat.cast_nonneg _)
  · filter_upwards [eventually_gt_atTop 0] with k hk
    refine (mul_le_mul_of_nonneg_left (hU k hk) (Nat.cast_nonneg k)).trans ?_
    change (k:ℝ) * _ ≤ (k:ℝ) * width F.W F.A k + 1 / k
    rw [mul_add]
    apply le_of_eq
    congr 1
    field_simp

end
end StructureCompetition.SharedReadout
