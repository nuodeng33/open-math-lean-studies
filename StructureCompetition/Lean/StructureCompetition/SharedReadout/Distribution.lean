module

public import StructureCompetition.SharedReadout.Limit

/-!
# Testing asymptotically optimal lists

SHARED-READOUT.md §2, distribution assertion. The center in every
position can be any angle attaining the minimum for that position.
First prove a one-sided estimate for nonnegative tests, then apply it
to both signs after translation. No removal of repeated labels.
-/

@[expose] public section
namespace StructureCompetition.SharedReadout
open Real Set Filter Topology
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (F : SharedFamily E)

def angularAverage (ψ : ℝ → ℝ) : ℝ :=
  mass (fun t => density F t * ψ t) π / mass (density F) π

def optimalRatio (T : ∀ k : ℕ, Fin k → Space E) : Prop :=
  Tendsto (fun k => worst F.W (T k) / width F.W F.A k) atTop (𝓝 1)

def optimalScale (T : ∀ k : ℕ, Fin k → Space E) : Prop :=
  Tendsto (fun k : ℕ => (k:ℝ) * worst F.W (T k)) atTop (𝓝 (mass (density F) π / 2))

variable {T : ∀ k : ℕ, Fin k → Space E} {c : ∀ k : ℕ, Fin k → ℝ}

theorem ratio_iff_scale (hF : regularDensity F) : optimalRatio F T ↔ optimalScale F T := by
  have hm := leading_constant F hF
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

theorem optimal_tendsto_zero (ho : optimalScale F T) :
    Tendsto (fun k => worst F.W (T k)) atTop (𝓝 0) := by
  have h := Tendsto.div_atTop ho (tendsto_natCast_atTop_atTop (R := ℝ))
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact mul_div_cancel_left₀ _ (by positivity : (k:ℝ) ≠ 0)

theorem empirical_lower (hT : ∀ k i, T k i ∈ grass F.A)
    (hc : ∀ k i, closest F.frame (T k i) (c k i)) (ho : optimalScale F T)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hn : ∀ t, 0 ≤ ψ t)
    {b : ℝ} (hb : b < angularAverage F ψ) :
    ∀ᶠ k in atTop, b < empirical (c k) ψ := by
  rw [angularAverage,lt_div_iff₀' (density_mass_pos F)] at hb
  obtain ⟨n,a,ha,ha',h⟩ := select_score F hψ hb
  obtain ⟨r,hr,hw⟩ := weighted_cover F n ha ha' hψ hn
  have ht := (Tendsto.const_mul 2 ho).mul_const (b+a)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at ht
  filter_upwards [ht.eventually (gt_mem_nhds h),
    (optimal_tendsto_zero F ho).eventually (gt_mem_nhds hr),eventually_gt_atTop 0] with k hk he hk'
  have hu := hw hk' (T k) (hT k) (c k) (hc k) he
  have hl := hk.trans_le hu
  exact lt_of_add_lt_add_right (lt_of_mul_lt_mul_left hl
    (mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (worst_nonneg _ _))))

lemma angular_shift {ψ : ℝ → ℝ} (hp : Continuous ψ) (b : ℝ) :
    angularAverage F (fun t => b+ψ t) = b + angularAverage F ψ := by
  have h₁ := envelope_mass_weighted F (show Continuous (fun t => b + ψ t) from
    continuous_const.add hp)
  have h₂ := ((envelope_mass F).mul_const b).add (envelope_mass_weighted F hp)
  have he : mass (fun t => density F t * (b+ψ t)) π =
      mass (density F) π * b + mass (fun t => density F t * ψ t) π := by
    apply tendsto_nhds_unique h₁
    refine h₂.congr (fun n => ?_)
    have h := envelope_continuous F n
    dsimp only [mass]
    simp only [mul_add]
    rw [intervalIntegral.integral_add (f := fun t => envelope F n t * b)
      (g := fun t => envelope F n t * ψ t)
      ((show Continuous (fun t => envelope F n t * b) from h.mul continuous_const).intervalIntegrable _ _)
      ((show Continuous (fun t => envelope F n t * ψ t) from h.mul hp).intervalIntegrable _ _),
      intervalIntegral.integral_mul_const]
  rw [angularAverage,angularAverage,he,add_div,mul_div_cancel_left₀ _ (density_mass_pos F).ne']

lemma angular_neg (ψ : ℝ → ℝ) :
    angularAverage F (fun t => -ψ t) = -angularAverage F ψ := by
  simp only [angularAverage,mass,mul_neg,intervalIntegral.integral_neg,neg_div]

lemma empirical_shift {k : ℕ} (hk : 0 < k) (c : Fin k → ℝ) (ψ : ℝ → ℝ) (b : ℝ) :
    empirical c (fun t => b+ψ t) = b + empirical c ψ := by
  rw [empirical,empirical,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,add_div,mul_div_cancel_left₀ _ (by positivity : (k:ℝ) ≠ 0)]

lemma empirical_neg {k : ℕ} (c : Fin k → ℝ) (ψ : ℝ → ℝ) :
    empirical c (fun t => -ψ t) = -empirical c ψ := by
  simp only [empirical,Finset.sum_neg_distrib,neg_div]

theorem empirical_convergence_bounded (hT : ∀ k i, T k i ∈ grass F.A)
    (hc : ∀ k i, closest F.frame (T k i) (c k i)) (ho : optimalScale F T)
    {ψ : ℝ → ℝ} (hp : Continuous ψ) (hB : ∃ B, ∀ t, |ψ t| ≤ B) :
    Tendsto (fun k => empirical (c k) ψ) atTop (𝓝 (angularAverage F ψ)) := by
  obtain ⟨B,hB⟩ := hB
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have h := empirical_lower F hT hc ho
      (show Continuous (fun t => B+ψ t) from continuous_const.add hp)
      (fun t => by linarith [(abs_le.mp (hB t)).1])
      (show B+b < angularAverage F (fun t => B+ψ t) by rw [angular_shift F hp]; linarith)
    filter_upwards [h,eventually_gt_atTop 0] with k he hk
    rw [empirical_shift hk] at he
    exact lt_of_add_lt_add_left he
  · intro b hb
    have hneg : Continuous (fun t => -ψ t) := hp.neg
    have h := empirical_lower F hT hc ho
      (show Continuous (fun t => B + -ψ t) from continuous_const.add hneg)
      (fun t => by linarith [(abs_le.mp (hB t)).2])
      (show B + -b < angularAverage F (fun t => B + -ψ t) by
        rw [angular_shift F hneg,angular_neg F ψ]; linarith)
    filter_upwards [h,eventually_gt_atTop 0] with k he hk
    rw [empirical_shift hk,empirical_neg] at he
    exact neg_lt_neg_iff.mp (lt_of_add_lt_add_left he)

end
end StructureCompetition.SharedReadout
