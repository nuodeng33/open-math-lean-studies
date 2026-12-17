module

public import MAISDecayObjective

@[expose] public section

/-! The single-neuron maximization in (1), directly in the published definitions.
The output optimization is a completion of squares, including attainment. -/
namespace MAIS.Decay
noncomputable section
variable {G : Type*} [Group G] [Fintype G]

/-- The fiber ab = c is parametrized bijectively by a ↦ (a,a⁻¹c). -/
def fiberProfile (u v : G → ℝ) (c : G) :=
  (∑ a, max 0 (u a + v (a⁻¹*c))) / (Fintype.card G : ℝ)^2

theorem correlation_eq_profile (u v w : G → ℝ) :
    correlation u v w = ∑ c, w c * center (fiberProfile u v) c := by
  have row (a : G) : (∑ b, center w (a*b)*max 0 (u a+v b)) =
      ∑ c, center w c * max 0 (u a + v (a⁻¹*c)) := by
    simpa using Equiv.sum_comp (Equiv.mulLeft a)
      (fun c => center w c * max 0 (u a + v (a⁻¹*c)))
  calc
    _ = ∑ c, center w c * fiberProfile u v c := by
      unfold correlation fiberProfile
      simp only [row, ← mul_div_assoc, Finset.mul_sum, ← Finset.sum_div]
      rw [Finset.sum_comm]
    _ = _ := by
      simp only [center, mean, sub_mul, mul_sub, Finset.sum_sub_distrib,
        ← Finset.sum_mul, ← Finset.mul_sum]
      ring

private theorem output_square (u v w : G → ℝ) (L : ℝ) :
    (∑ c, (center (fiberProfile u v) c - 2*L*w c)^2) =
      sqNorm (center (fiberProfile u v)) - (2*L)^2*(sqNorm u+sqNorm v)
       + 4 * L * (L * parameterSqNorm u v w - correlation u v w) := by
  rw [correlation_eq_profile]
  have pt (c : G) : (center (fiberProfile u v) c - 2*L*w c)^2 =
      (center (fiberProfile u v) c)^2 - 4*L*(w c * center (fiberProfile u v) c) +
      (2*L)^2 * (w c)^2 := by ring
  simp only [pt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, parameterSqNorm, sqNorm]
  ring

theorem fiberProfile_bound [Nontrivial G] (u v : G → ℝ) :
    sqNorm (center (fiberProfile u v)) ≤ (2*decayThreshold G)^2*(sqNorm u+sqNorm v) := by
  have hp := decayThreshold_pos (G := G)
  let w := fun c => center (fiberProfile u v) c / (2 * decayThreshold G)
  have hz (c : G) : center (fiberProfile u v) c - 2*decayThreshold G*w c = 0 :=
    sub_eq_zero.mpr (mul_div_cancel₀ _ (by positivity : 2*decayThreshold G ≠ 0)).symm
  have hs := output_square u v w (decayThreshold G)
  simp only [hz, zero_pow (by decide : (2:ℕ) ≠ 0), Finset.sum_const_zero] at hs
  have hu := (decayThreshold_le_iff_single_bound (decayThreshold G)).1 le_rfl u v w
  have hx := mul_nonneg (by positivity : 0 ≤ 4 * decayThreshold G) (sub_nonneg.mpr hu)
  linarith only [hs, hx]

/-- Formula (1) is an *attained* maximum: twice Λ is the largest centered
fiber-profile norm divided by the joint input norm. -/
theorem decayThreshold_variational [Nontrivial G] :
    IsGreatest {r : ℝ | ∃ u v : G → ℝ, 0 < sqNorm u + sqNorm v ∧
      r = Real.sqrt (sqNorm (center (fiberProfile u v))) / Real.sqrt (sqNorm u + sqNorm v)}
      (2 * decayThreshold G) := by
  have hp := decayThreshold_pos (G := G)
  have hr (s : ℝ) : Real.sqrt ((2*decayThreshold G)^2 * s) =
      2 * decayThreshold G * Real.sqrt s := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  constructor
  · obtain ⟨u, v, w, hN, he⟩ := (decayThreshold_isGreatest (G := G)).1
    have hc := (eq_div_iff hN.ne').mp he
    have hs := output_square u v w (decayThreshold G)
    rw [hc, sub_self, mul_zero, add_zero] at hs
    have hq : sqNorm (center (fiberProfile u v)) = (2*decayThreshold G)^2*(sqNorm u+sqNorm v) := by
      refine le_antisymm (fiberProfile_bound u v) (sub_nonneg.mp ?_)
      rw [← hs]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hS : 0 < sqNorm u + sqNorm v := by
      by_contra! hn
      have hq0 : sqNorm (center (fiberProfile u v)) = 0 := by
        exact le_antisymm (hq.trans_le (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hn))
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hw (c : G) : center (fiberProfile u v) c = 0 :=
        sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp
          hq0 c (Finset.mem_univ c))
      rw [correlation_eq_profile] at hc
      simp only [hw, mul_zero, Finset.sum_const_zero] at hc
      exact (mul_pos hp hN).ne' hc
    refine ⟨u, v, hS, (eq_div_iff (by positivity)).mpr ?_⟩
    rw [hq, hr]
  · rintro r ⟨u,v,hs,rfl⟩
    apply (div_le_iff₀ (by positivity)).mpr
    exact (Real.sqrt_le_sqrt (fiberProfile_bound u v)).trans_eq (hr _)

#print axioms correlation_eq_profile
#print axioms fiberProfile_bound
#print axioms decayThreshold_variational
end
end MAIS.Decay
