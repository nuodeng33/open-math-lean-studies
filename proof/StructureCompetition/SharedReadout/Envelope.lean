module

public import StructureCompetition.SharedReadout.Density

/-!
# Continuous lower approximations to the incidence density

Penalizing angular error by n gives a sequence of continuous functions
increasing pointwise to the density. This replaces the discontinuous
tolerance functions in SHARED-READOUT.md §2, lines 84–93.
-/

@[expose] public section
namespace StructureCompetition.SharedReadout
open Set Real Filter Topology
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

def envelope (F : SharedFamily E) (n : ℕ) (t : ℝ) : ℝ :=
  ⨅ S : grass F.A, sigma F S.val + n * loss S.val (direction F.frame t)

variable (F : SharedFamily E) (n : ℕ) (t : ℝ)

lemma envelope_le {S : Space E} (hS : S ∈ grass F.A) :
    envelope F n t ≤ sigma F S + n * loss S (direction F.frame t) := by
  refine ciInf_le ⟨0,?_⟩ (⟨S,hS⟩ : grass F.A)
  rintro _ ⟨T,rfl⟩
  exact add_nonneg (sigma_nonneg _ _) (mul_nonneg (Nat.cast_nonneg _) (loss_nonneg _ _))

lemma grass_nonempty : (grass F.A).Nonempty :=
  (family_exists F.through).mono (subset_grass F.A)

lemma envelope_lower : width F.W F.A 1 ≤ envelope F n t := by
  let : Nonempty (grass F.A) := (grass_nonempty F).to_subtype
  exact le_ciInf fun S => (sigma_lower F S.property).trans
    (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (loss_nonneg _ _)))

theorem envelope_pos : 0 < envelope F n t := F.pos.trans_le (envelope_lower F n t)

theorem envelope_le_density : envelope F n t ≤ density F t := by
  obtain ⟨S,hS,hz,he⟩ := density_attained F t
  have h := envelope_le F n t hS
  rwa [he,loss_of_mem hz,mul_zero,add_zero] at h

theorem envelope_mono (t : ℝ) : Monotone (fun n => envelope F n t) := by
  intro m n h
  let : Nonempty (grass F.A) := (grass_nonempty F).to_subtype
  exact le_ciInf fun S => (envelope_le F m t S.property).trans
    (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h)
      (loss_nonneg _ _)) _)

lemma envelope_compare (u : ℝ) :
    envelope F n t ≤ envelope F n u + n * dist (direction F.frame t) (direction F.frame u) := by
  let : Nonempty (grass F.A) := (grass_nonempty F).to_subtype
  apply sub_le_iff_le_add.mp
  refine le_ciInf ?_
  intro S
  have h : loss S.val (direction F.frame t) ≤ loss S.val (direction F.frame u) +
      dist (direction F.frame t) (direction F.frame u) :=
    Metric.infDist_le_infDist_add_dist
  linarith [envelope_le F n t S.property,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

theorem envelope_continuous : Continuous (envelope F n) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  have h : Tendsto (fun u => (n:ℝ) * dist (direction F.frame u) (direction F.frame s))
      (𝓝 s) (𝓝 0) := by
    have hc : Continuous (fun u => (n:ℝ) * dist (direction F.frame u) (direction F.frame s)) :=
      continuous_const.mul ((direction_continuous F.frame).dist continuous_const)
    have he := hc.tendsto s
    simpa only [dist_self,mul_zero] using he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => dist_nonneg) ?_
  intro u
  dsimp only
  rw [Real.dist_eq,abs_le]
  have b := envelope_compare F n s u
  rw [dist_comm] at b
  constructor <;> linarith [envelope_compare F n u s]

theorem envelope_tendsto :
    Tendsto (fun m => envelope F m t) atTop (𝓝 (density F t)) := by
  rw [tendsto_order]
  refine ⟨?_,fun a ha => Eventually.of_forall fun m => (envelope_le_density F m t).trans_lt ha⟩
  intro a ha
  obtain ⟨b,hb,hb'⟩ := exists_between ha
  obtain ⟨ε,he,h⟩ := density_near F t hb'
  obtain ⟨m,hm⟩ := exists_nat_gt (b/ε)
  rw [div_lt_iff₀ he] at hm
  filter_upwards [eventually_ge_atTop m] with j hj
  refine hb.trans_le ?_
  let : Nonempty (grass F.A) := (grass_nonempty F).to_subtype
  apply le_ciInf
  intro S
  rcases le_total (loss S.val (direction F.frame t)) ε with hv | hv
  · exact (h S.val S.property hv).le.trans
      (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (loss_nonneg _ _)))
  · exact (hm.le.trans (mul_le_mul (Nat.cast_le.mpr hj) hv he.le (Nat.cast_nonneg _))).trans
      (le_add_of_nonneg_left (sigma_nonneg _ _))

end
end StructureCompetition.SharedReadout
