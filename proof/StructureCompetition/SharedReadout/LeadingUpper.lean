module

public import StructureCompetition.SharedReadout.Approximation

/-!
# Upper estimate for the leading constant

Instead of rounding the number of centers in each step, integrate a
continuous majorant and split its range into k equal cells. This uses
exactly k choices and remains valid for limits of readout spaces.
See SHARED-READOUT.md §2, lines 95–102.
-/

@[expose] public section
namespace StructureCompetition.SharedReadout
open Real Set Filter Topology
noncomputable section

theorem weighted_mesh {g : ℝ → ℝ} (hg : Continuous g) {δ b : ℝ}
    (hd : 0 < δ) (hl : ∀ t, δ ≤ g t) (hb : mass g π / 2 < b) :
    ∀ᶠ k : ℕ in atTop, ∃ c : Fin k → ℝ, (∀ i, c i ∈ Icc (0:ℝ) π) ∧
      ∀ t ∈ Icc (0:ℝ) π, ∃ i, g (c i) * |t - c i| ≤ b / k := by
  have hp := fun t => hd.trans_le (hl t)
  have hI := mass_pos hg hp
  let ε := (2*b - mass g π) * δ / mass g π
  have he : 0 < ε := div_pos (mul_pos (by linarith) hd) hI
  obtain ⟨d,hD,h⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (hg.continuousOn : ContinuousOn g (Icc (0:ℝ) π))) ε he
  have hklarge := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop (mass g π / (2*δ*d)))
  filter_upwards [hklarge,eventually_gt_atTop 0] with k hK hk
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  rw [div_lt_iff₀ (by positivity)] at hK
  obtain ⟨c,hc,hh⟩ := mass_mesh hk hg fun u => (hp u).le
  refine ⟨c,hc,?_⟩
  intro t ht
  obtain ⟨i,hi⟩ := hh t ht
  obtain ⟨u,hu,hm⟩ := mass_distance hg (fun v => (hp v).le) (c i) t
  rw [hm] at hi
  have hmin := (mul_le_mul_of_nonneg_right (hl u) (abs_nonneg (t-c i))).trans hi
  have hdist : dist (c i) t < d := by
    rw [dist_comm,Real.dist_eq]
    have hsmall : mass g π / (2*k) < δ*d := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    exact lt_of_mul_lt_mul_left (hmin.trans_lt hsmall) hd.le
  have hu' := h (c i) (hc i) u (uIcc_subset_Icc (hc i) ht hu)
    ((Real.dist_le_of_mem_uIcc left_mem_uIcc hu).trans_lt hdist)
  rw [Real.dist_eq,abs_lt] at hu'
  refine ⟨i,?_⟩
  have hb' : |t-c i| ≤ mass g π / (2*k) / δ := by
    rw [le_div_iff₀ hd,mul_comm]
    exact hmin
  calc
    _ ≤ (g u + ε) * |t-c i| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ = g u * |t-c i| + ε * |t-c i| := add_mul _ _ _
    _ ≤ mass g π / (2*k) + ε * (mass g π / (2*k) / δ) :=
      add_le_add hi (mul_le_mul_of_nonneg_left hb' he.le)
    _ = b / k := by unfold ε; field_simp; ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (F : SharedFamily E)

theorem width_of_mesh {k : ℕ} (hk : 0 < k) (c : Fin k → ℝ)
    (hc : ∀ i, c i ∈ Icc (0:ℝ) π) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ t ∈ Icc (0:ℝ) π, ∃ i, density F (c i) * |t - c i| ≤ r) :
    width F.W F.A k ≤ r := by
  choose T hT hZ hσ using fun i => density_attained F (c i)
  rw [← width_grass F.W (family_exists F.through) hk]
  have hV (i) := grass_preserves_prefix F.marked (hT i)
  refine (width_le_worst F.W (fun i => (⟨T i,hT i⟩ : grass F.A))).trans
    (worst_from_circle F.sub F.frame hV hr ?_)
  intro t ht
  obtain ⟨i,hi⟩ := h t ht
  refine ⟨i,?_⟩
  rw [loss_incident F.frame (hZ i),incidence F.frame (hc i) (hZ i),mul_comm,
    show ‖residual (F.Vᗮ ⊓ F.W) (T i)‖ = density F (c i) from hσ i]
  exact (mul_le_mul_of_nonneg_left abs_sin_le_abs (density_pos _ _).le).trans hi

theorem leading_upper (hF : regularDensity F) {b : ℝ} (hb : mass (density F) π / 2 < b) :
    ∀ᶠ k : ℕ in atTop, (k:ℝ) * width F.W F.A k < b := by
  obtain ⟨a,ha,hab⟩ := exists_between hb
  have ht := (majorant_mass F hF).div_const 2
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds ha)).exists
  have hm := weighted_mesh (majorant_lipschitz F n).continuous F.pos
    (fun t => (density_lower F t).trans (majorant_ge F n t)) hn
  filter_upwards [hm,eventually_gt_atTop 0] with k h hk
  obtain ⟨c,hc,hq⟩ := h
  have hp : 0 < a := (half_pos (density_mass_pos F)).trans ha
  have h' : width F.W F.A k ≤ a / k := by
    apply width_of_mesh F hk c hc (by positivity)
    intro t ht'
    obtain ⟨i,hi⟩ := hq t ht'
    exact ⟨i,(mul_le_mul_of_nonneg_right (majorant_ge F n _) (abs_nonneg _)).trans hi⟩
  rw [le_div_iff₀ (by positivity),mul_comm] at h'
  exact h'.trans_lt hab

end
end StructureCompetition.SharedReadout
