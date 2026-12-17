module

public import O5QuadraticTensor

@[expose] public section

/-! The finite tensors in the support calculation are actual outputs of
the stated quadratic network with one neuron. The open-dynamics and
Gaussian support transfer is separate. -/
open Finset MAIS.Decay MAIS.SelectionSupport MAIS.SelectionNonzeroLimit MAIS.SelectionRadial
namespace MAIS.O5Regular
noncomputable section
variable {G I : Type} [Group G] [Fintype G] [DecidableEq G] [Fintype I]

def quadraticLogits (p : Params I G) (a b c : G) : ℝ :=
  ∑ i, (p.1 i a + p.2.1 i b)^2 * p.2.2 i c

def quadraticCentered (p : Params I G) : LogitTable G :=
  fun a b c => center (quadraticLogits p a b) c

def quadraticSpikes [DecidableEq I] (i₀ : I) (S : Finset (Key G)) : Params I G :=
  (fun i x => if i=i₀ then spike x else 0,
    fun i x => if i=i₀ then spike x else 0,
    fun i c => if i=i₀ then witnessReadout S c else 0)

theorem centered_quadratic_spikes [DecidableEq I] (i₀ : I) (S : Finset (Key G)) :
    quadraticCentered (quadraticSpikes i₀ S) = witnessTable S := by
  have h (a b c : G) : quadraticLogits (quadraticSpikes i₀ S) a b c = witnessTable S a b c := by
    unfold quadraticLogits
    rw [Finset.sum_eq_single i₀]
    · simpa [quadraticSpikes,witnessTable] using congrArg (· * witnessReadout S c) (square_spikes a b)
    · intro i _ hi
      simp [quadraticSpikes,hi]
    · simp
  have hm (a b : G) : mean (quadraticLogits (quadraticSpikes i₀ S) a b) = 0 := by
    unfold mean
    simp only [h,witnessTable,← Finset.mul_sum,readout_zero_mean,mul_zero,zero_div]
  funext a b c
  simp [quadraticCentered,center,hm,h]

theorem label_surj (k : Key G) : ∃ i : Species G, labelOf G i = k := by
  classical
  obtain ⟨φ,hφ,hE⟩ := Finset.mem_image.mp k.2
  exact ⟨⟨φ,hφ⟩,Subtype.ext hE⟩

def quadraticCutoff (G : Type) [Group G] [Fintype G] [DecidableEq G] :=
  ((2 : ℕ) : ℝ) / ((Fintype.card G : ℝ) * Real.sqrt (((2 : ℕ) : ℝ)*(Fintype.card G : ℝ)+((14 : ℕ) : ℝ)) *
    Real.sqrt (Fintype.card (Species G) : ℝ))

theorem quadratic_witness_strict (S : Finset (Key G)) (hS : S.Nonempty)
    {ε : ℝ} (hε : 0 < ε) (hc : ε < quadraticCutoff G) :
    witnessTable S ≠ 0 ∧
    (∀ k ∈ S, ε < spectralWeight (labelOf G) (Subtype.val : Species G → G → ℂ) (witnessTable S) k) ∧
    ∀ k ∉ S, spectralWeight (labelOf G) (Subtype.val : Species G → G → ℂ) (witnessTable S) k = 0 := by
  classical
  let g := (Fintype.card G : ℝ)
  let d := ((selected S).card : ℝ)
  let m := (Fintype.card (Species G) : ℝ)
  let B := Real.sqrt (2*g+14)*Real.sqrt m/g
  have hg : 0 < g := by positivity
  have Hd : d ≤ m := Nat.cast_le.mpr (Finset.card_le_univ _)
  have hd : 0 < d := by
    obtain ⟨k,hk⟩ := hS
    obtain ⟨i,hi⟩ := label_surj k
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i,by simp [selected,hi,hk]⟩)
  have hs : logitNorm (witnessTable S)^2 = (2*g+14)*d/g^2 := witness_norm_sq S
  have h₀ : 0 < logitNorm (witnessTable S) := by
    have hPos : 0 < (2*g+14)*d/g^2 := by positivity
    have hnon := Real.sqrt_nonneg ((∑ a, ∑ b, ∑ c, witnessTable S a b c ^ 2) / (Fintype.card G:ℝ)^3)
    change 0 ≤ logitNorm (witnessTable S) at hnon
    rw [← hs,sq_pos_iff] at hPos
    exact hnon.lt_of_ne hPos.symm
  have hv : witnessTable S ≠ 0 := by
    intro h
    simp [h,logitNorm] at h₀
  have hB : logitNorm (witnessTable S) ≤ B := by
    apply (sq_le_sq₀ h₀.le (by positivity : 0 ≤ B)).mp
    unfold B
    rw [hs,div_pow,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ 2*g+14),
      Real.sq_sqrt (hd.le.trans Hd)]
    gcongr
  have hprod : ε * logitNorm (witnessTable S) < 2 / g^2 := by
    have hScale : (g*Real.sqrt (2*g+14)*Real.sqrt m) = B*g^2 := by
      unfold B
      field_simp
    have hm : 0 < m := hd.trans_le Hd
    have hC := (lt_div_iff₀ (by positivity : 0 < g*Real.sqrt (2*g+14)*Real.sqrt m)).mp hc
    rw [hScale,← mul_assoc] at hC
    exact (mul_le_mul_of_nonneg_left hB hε.le).trans_lt ((lt_div_iff₀ (by positivity)).mpr hC)
  refine ⟨hv, ?_, ?_⟩
  · intro k hk
    obtain ⟨i,hi⟩ := label_surj k
    have hIs : i ∈ selected S := by simp [selected,hi,hk]
    have hL := pairing_le_classWeight (labelOf G) (fun j => characterPairing (witnessTable S) j.val) h₀ i
    rw [hi, witness_pairing, if_pos hIs] at hL
    have hpair : ‖(2:ℂ)/(Fintype.card G:ℂ)^2‖ = 2/g^2 := by
      simp [norm_pow,g]
    rw [hpair] at hL
    exact (mul_lt_mul_iff_right₀ h₀).mp (by simpa only [spectralWeight, mul_comm] using hprod.trans_le hL)
  · intro k hk
    unfold spectralWeight classWeight
    have H (i : Species G) (hi : i ∈ Finset.univ.filter fun j => labelOf G j = k) :
        (‖characterPairing (witnessTable S) i.val‖ / logitNorm (witnessTable S))^2 = 0 := by
      have ht : labelOf G i = k := (Finset.mem_filter.mp hi).2
      rw [witness_pairing,if_neg (by simp [selected,ht,hk])]
      simp
    rw [Finset.sum_eq_zero H,Real.sqrt_zero]

end
end MAIS.O5Regular
#print axioms MAIS.O5Regular.centered_quadratic_spikes
#print axioms MAIS.O5Regular.quadratic_witness_strict
