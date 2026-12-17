module

public import O5Barrier
public import MAISSelectionNonzeroLimit

@[expose] public section

/-! From the physical normalized gap to persistent spectral detection.
The finite regular character expansion is an explicit premise, as in the
reused spectral certificate. No terminal weight convergence is required. -/
open Set Filter Topology Real MAIS.Decay
open MAIS.SelectionEnergy MAIS.SelectionRadial MAIS.SelectionNormalizedFlow MAIS.SelectionNonzeroLimit
  MAIS.SelectionSupport MAIS.SelectionPositiveBarrier
namespace MAIS.SelectionPositiveBarrier
noncomputable section
variable {I G : Type*} [Fintype I] [Fintype G] [Group G]

omit [Group G] [Fintype G] in
theorem individual (x y z : ℝ) :
    |z * max 0 (x+y)| ≤ x^2 + y^2 + z^2 := by
  rw [abs_mul,abs_of_nonneg (le_max_left 0 (x+y))]
  by_cases h : 0 ≤ x+y
  · rw [max_eq_right h]
    nlinarith [sq_nonneg (x-y),sq_nonneg (x+y-|z|),sq_abs z]
  · rw [max_eq_left (le_of_not_ge h),mul_zero]
    positivity

omit [Group G] in
theorem logit_bound_sharp (p : Params I G) (a b c : G) :
    |rawLogits p a b c| ≤ normSq p := by
  unfold rawLogits networkLogits normSq networkSqNorm
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  calc
    _ ≤ (p.1 i a)^2 + (p.2.1 i b)^2 + (p.2.2 i c)^2 := individual _ _ _
    _ ≤ _ := by
      unfold parameterSqNorm sqNorm
      have h (v : G → ℝ) (a : G) : (v a)^2 ≤ ∑ j, (v j)^2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ a)
      gcongr <;> apply h

omit [Group G] in
theorem sum_center_sq (z : G → ℝ) : ∑ c, (MAIS.Decay.center z c)^2 ≤ ∑ c, (z c)^2 := by
  by_cases hG : (Fintype.card G : ℝ) = 0
  · haveI : IsEmpty G := Fintype.card_eq_zero_iff.mp (by exact_mod_cast hG)
    simp
  have hs : (∑ c, z c) = (Fintype.card G : ℝ) * mean z := by
    rw [mean,mul_comm,div_mul_cancel₀ _ hG]
  have eq (c : G) : (center z c)^2 = (z c)^2 - 2 * mean z * z c + (mean z)^2 := by
    unfold MAIS.Decay.center; ring
  simp only [eq,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum,hs]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card G)) (sq_nonneg (mean z))]

theorem centered_norm_bound (p : Params I G) : logitNorm (centeredLogits p) ≤ normSq p := by
  unfold logitNorm
  apply (Real.sqrt_le_left (normSq_nonneg p)).mpr
  rw [div_le_iff₀ (by positivity : 0 < (Fintype.card G : ℝ)^3)]
  have h (a b : G) : ∑ c, (centeredLogits p a b c)^2 ≤ Fintype.card G * (normSq p)^2 := by
    refine (sum_center_sq (rawLogits p a b)).trans ?_
    rw [← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
    apply Finset.sum_le_sum
    intro c _
    rw [← sq_abs (rawLogits p a b c)]
    exact pow_le_pow_left₀ (abs_nonneg _) (logit_bound_sharp p a b c) _
  apply (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => h a b).trans_eq
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

theorem norm_gap_to_correlation (rate : ℝ) (p : Params I G) (h : 0 < normSq p) :
    (rate - energyGap rate p) * normSq p ≤ correctLabelAverage (centeredLogits p) := by
  have he := log_card_sub_correlation_le_networkCrossEntropy p.1 p.2.1 p.2.2
  rw [network_correlation_eq_centered_logits] at he
  have eq : energyGap rate p * normSq p = objective rate p - log (Fintype.card G : ℝ) := by
    unfold energyGap
    rw [div_mul_cancel₀ _ h.ne']
    exact congrArg (objective rate p - ·) (decayObjective_zero (G:=G) (ι:=I) rate)
  unfold objective decayObjective normSq at eq
  unfold correctLabelAverage centeredLogits rawLogits normSq
  nlinarith only [he,eq]

variable {J K : Type*} [Fintype J] [DecidableEq K]

theorem persistent_keys [DecidableEq G] (χ : J → G → ℂ) (cls : J → K) (d : J → ℕ)
    (hχ : ∀ x : G, (∑ i, (d i : ℝ) * (χ i x).re) =
      (if x = 1 then (Fintype.card G : ℝ) else 0) - 1)
    {rate a ε : ℝ} (ha : 0 < a) (hr : a ≤ rate) (he : 0 < ε)
    (hε : ε * (∑ i, (d i : ℝ)) < a)
    {p v : ℝ → Params I G} (hflow : Traj rate p v)
    (h0 : 0 < normSq (p 0)) (hg : energyGap rate (p 0) ≤ rate-a)
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ k, ε < spectralWeight cls χ (centeredLogits (p T)) k := by
  let q := p T
  have hn : 0 < normSq q := no_zero hflow h0 hT
  have hbar : energyGap rate q ≤ rate - a :=
    gap_barrier (sub_nonneg.mpr hr) hflow h0 hg hT
  have hh := norm_gap_to_correlation rate q hn
  have hc : a * normSq q ≤ correctLabelAverage (centeredLogits q) := by
    exact (mul_le_mul_of_nonneg_right (by linarith : a ≤ rate - energyGap rate q) hn.le).trans hh
  have hp : 0 < correctLabelAverage (centeredLogits q) := (mul_pos ha hn).trans_le hc
  have hz : centeredLogits q ≠ 0 := by
    intro h
    rw [h] at hp
    simp [correctLabelAverage] at hp
  have hS : ∀ a b, ∑ c, centeredLogits q a b c = 0 := by
    intro a b
    simp only [centeredLogits,MAIS.Decay.center,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul]
    rw [mean,mul_comm (Fintype.card G : ℝ),div_mul_cancel₀ _ (by positivity),sub_self]
  apply exists_classWeight_gt_of_correctLabelAverage _ d χ cls (logitNorm_pos hz) hS hχ
  calc
    _ = logitNorm (centeredLogits q) * (ε * ∑ i, (d i : ℝ)) := by ring
    _ ≤ normSq q * (ε * ∑ i, (d i : ℝ)) :=
      mul_le_mul_of_nonneg_right (centered_norm_bound q) (by positivity)
    _ < normSq q * a := mul_lt_mul_of_pos_left hε hn
    _ ≤ _ := by rw [mul_comm]; exact hc

end
end MAIS.SelectionPositiveBarrier
#print axioms MAIS.SelectionPositiveBarrier.persistent_keys
