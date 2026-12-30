module

public import LogRank.PhotonRobustMix
public import LogRank.PhotonFilter

/-! The test on a superposition reads the correlation and the two
mean square norms directly, without a postselection hypothesis. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Photon

open Finset Matrix Real StatePick
open scoped Classical
variable {X I J : Type} [Fintype I] [Fintype J] {S T : Finset X} {a κ δ : ℝ}

private def block (L : Matrix J I ℝ) : Matrix (J ⊕ I) (J ⊕ I) ℝ :=
  Matrix.of (Sum.elim (fun j => Sum.elim 0 (L j)) 0)

private theorem block_in (L : Matrix J I ℝ) (u : J → ℝ) (z : I → ℝ) :
    block L *ᵥ Sum.elim u z = Sum.elim (L *ᵥ z) 0 := by
  funext k
  cases k <;> simp [block, mulVec, dotProduct, Fintype.sum_sum_type]

private theorem block_out (L : Matrix J I ℝ) (u : J → ℝ) (z : I → ℝ) :
    (block L)ᵀ *ᵥ Sum.elim u z = Sum.elim (0 : J → ℝ) (Lᵀ *ᵥ u) := by
  funext k
  cases k <;> simp [block, mulVec, dotProduct, Fintype.sum_sum_type]

private theorem scaled_pair (v u : J → ℝ) (x z : I → ℝ) :
    ((1/√2:ℝ) • Sum.elim v x) ⬝ᵥ ((1/√2:ℝ) • Sum.elim u z) =
    (v ⬝ᵥ u + x ⬝ᵥ z)/2 := by
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← sq, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  ring

private theorem block_score (z : X → I → ℝ) (u : X → J → ℝ)
    (L : Matrix J I ℝ) (i : X) :
    signal z u i ⬝ᵥ block L *ᵥ signal z u i = u i ⬝ᵥ L *ᵥ z i / 2 := by
  rw [show signal z u i = (1/√2:ℝ) • Sum.elim (u i) (z i) from rfl,
    mulVec_smul, block_in, scaled_pair, dotProduct_zero, add_zero]

private theorem block_reverse (z : X → I → ℝ) (u : X → J → ℝ)
    (L : Matrix J I ℝ) (i : X) :
    signal z u i ⬝ᵥ (block L * (block L)ᵀ) *ᵥ signal z u i =
      ((Lᵀ *ᵥ u i) ⬝ᵥ (Lᵀ *ᵥ u i)) / 2 := by
  rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  rw [show signal z u i = (1/√2:ℝ) • Sum.elim (u i) (z i) from rfl,
    mulVec_smul, block_out, scaled_pair, dotProduct_zero, zero_add]

private theorem block_forward (z : X → I → ℝ) (u : X → J → ℝ)
    (L : Matrix J I ℝ) (i : X) :
    signal z u i ⬝ᵥ ((block L)ᵀ * block L) *ᵥ signal z u i =
      ((L *ᵥ z i) ⬝ᵥ (L *ᵥ z i)) / 2 := by
  rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]
  rw [show signal z u i = (1/√2:ℝ) • Sum.elim (u i) (z i) from rfl,
    mulVec_smul, block_in, scaled_pair, dotProduct_zero, add_zero]

private theorem avg_upper (M : Matrix X I ℝ) (P : Matrix I I ℝ) (hs : S.Nonempty)
    (h : ∑ i ∈ S, M i ⬝ᵥ P *ᵥ M i ≤ S.card * a) :
    (avg M S * P).trace ≤ a := by
  apply le_of_mul_le_mul_left _ (StatePick.card_pos hs)
  rwa [scaled_trace]

theorem robust_mean (z : X → I → ℝ) (u : X → J → ℝ) (L : Matrix J I ℝ)
    (ha : 0 < a) (hk : 0 < κ) (hδ : κ^2/a ≤ δ) (hδ' : δ < 1)
    (hz : ∀ x, z x ⬝ᵥ z x = 1) (hu : ∀ x, u x ⬝ᵥ u x = 1)
    (hsub : S ⊆ T) (hs : S.Nonempty) (hd : (T \ S).Nonempty)
    (h₀ : S.card * κ ≤ ∑ i ∈ S, u i ⬝ᵥ L *ᵥ z i)
    (h₁ : ∑ i ∈ T \ S, u i ⬝ᵥ L *ᵥ z i ≤ (T \ S).card * (-κ))
    (h₂ : ∑ i ∈ S, (Lᵀ *ᵥ u i) ⬝ᵥ (Lᵀ *ᵥ u i) ≤ S.card * (2*a))
    (h₃ : ∑ i ∈ T \ S, (Lᵀ *ᵥ u i) ⬝ᵥ (Lᵀ *ᵥ u i) ≤ (T \ S).card * (2*a))
    (h₄ : ∑ i ∈ T, (L *ᵥ z i) ⬝ᵥ (L *ᵥ z i) ≤ T.card * (2*(a*δ))) :
    let p := (S.card:ℝ) / T.card
    κ^2 * p * (1-p) / a * (log (1/δ) - 1) ≤
      p*(view (signal z u) S).val + (1-p)*(view (signal z u) (T \ S)).val -
      (view (signal z u) T).val := by
  intro p
  have ht := hs.mono hsub
  have hp : 0 < p := div_pos (StatePick.card_pos hs) (StatePick.card_pos ht)
  have hp' : p < 1 := by
    apply (div_lt_one (StatePick.card_pos ht)).mpr
    have h₁ := card_sdiff_add_card_eq_card hsub
    have h₂ := hd.card_pos
    exact_mod_cast (show S.card < T.card by omega)
  apply robust_mix _ _ _ (block L) ha hk hδ hδ' hp hp'
    (trace_one (signal_unit z u hz hu) hs) (trace_one (signal_unit z u hz hu) hd)
    (split_avg _ hsub ht)
  · have hL : κ/2 ≤ (avg (signal z u) S * block L).trace := by
      apply le_of_mul_le_mul_left _ (StatePick.card_pos hs)
      rw [scaled_trace]
      simp_rw [block_score, ← Finset.sum_div]
      linarith only [h₀]
    have hR : (avg (signal z u) (T \ S) * block L).trace ≤ -κ/2 := by
      apply avg_upper _ _ hd
      simp_rw [block_score, ← Finset.sum_div]
      linarith only [h₁]
    linarith only [hL, hR]
  · apply avg_upper _ _ hs
    simp_rw [block_reverse, ← Finset.sum_div]
    linarith only [h₂]
  · apply avg_upper _ _ hd
    simp_rw [block_reverse, ← Finset.sum_div]
    linarith only [h₃]
  apply avg_upper _ _ ht
  simp_rw [block_forward, ← Finset.sum_div]
  linarith only [h₄]

end LogRank.Photon
