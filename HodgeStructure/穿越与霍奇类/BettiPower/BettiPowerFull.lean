import BettiPowerLoss
noncomputable section
namespace BettiPower
open Real

variable {I J : Type*} [Fintype I] [Fintype J] (F : J → I → ℝ)


theorem positive (K : Type*) [Fintype K] [Nonempty K] : 0 < dim K :=
  Nat.cast_pos.mpr Fintype.card_pos

theorem threshold {c w v ε : ℝ} (hw : 0 < w) (hv : 0 < v) (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ D : ℝ, ∃ T : ℝ, 0 ≤ T ∧ ∀ t > T,
      c + D + η * (w*v) * t < ε*t := by
  let η := ε/2/(w*v)
  have h : η*(w*v) = ε/2 := div_mul_cancel₀ _ (mul_pos hw hv).ne'
  refine ⟨η,by unfold η; positivity,?_⟩
  intro D
  refine ⟨max 0 ((c+D)/(ε/2)),le_max_left _ _,?_⟩
  intro t ht
  have h1 := (div_lt_iff₀ (half_pos he)).mp ((le_max_right _ _).trans_lt ht)
  rw [h]
  linarith

variable [Nonempty I] [Nonempty J]

theorem saturation (hf : Strong F) {ε : ℝ} (he : 0 < ε) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ t > T, ∀ (q : I → ℤ), q ≠ 0 → Budget q t (dim J) →
        ∀ p, (∀ j, |gap F q p j| ≤ exp (1-dim I*t)) →
          (∀ i, exp ((dim J-ε)*t) < |(q i : ℝ)|) ∧
          (∀ j, exp (1-(dim I+ε)*t) < |gap F q p j|) := by
  let δ := min ε (dim J)
  have hd : 0 < δ := lt_min he (positive J)
  obtain ⟨η,hη,bnd⟩ := threshold (c:=dim J) (positive I) (positive J) hd
  obtain ⟨D,hD⟩ := hf η hη
  obtain ⟨T,hT,hu⟩ := bnd D
  refine ⟨T,hT,?_⟩
  intro t ht q hq hb p h
  have ht0 := hT.trans ht.le
  have hz := hD q hq p
  have hn := (block F hz).1
  have hj : ∀ j, log |gap F q p j| ≤ 1-dim I*t := by
    intro j
    simpa using log_le_log (abs_pos.mpr (hn j)) (h j)
  have hi := cap_bound hb ht0 (positive J).le
  have hl := losses F hz hb ht0 hη.le h
  have hδ : δ*t ≤ ε*t := mul_le_mul_of_nonneg_right (min_le_left _ _) ht0
  have hbd := hu t ht
  constructor
  · intro i
    obtain ⟨j⟩ := ‹Nonempty J›
    have hpos : 0 ≤ (dim J-δ)*t := mul_nonneg (sub_nonneg.mpr (min_le_right _ _)) ht0
    have hq' : (dim J-δ)*t < clipped (q i) := by linarith only [hl i j,hj j,hbd]
    exact lt_of_le_of_lt (exp_le_exp.mpr (by linarith only [hδ])) (large_coord hq' hpos)
  · intro j
    obtain ⟨i⟩ := ‹Nonempty I›
    rw [← exp_log (abs_pos.mpr (hn j)),exp_lt_exp]
    linarith only [hl i j,hi i,hbd,hδ]

end BettiPower
