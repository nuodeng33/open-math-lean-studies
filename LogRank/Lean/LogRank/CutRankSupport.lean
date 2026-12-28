module

public import LogRank.CutRankCross

/-! Square probe frames whose active columns lie in one fixed set for all anchors. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Matrix Moment Finset Real
variable {Y H I K L : Type} [Fintype H] [Fintype I] [Fintype K] [Fintype L]
    {m n r : ℕ} {T : Finset Y}

def cutEmbedding (H : Type) [Fintype H] {m : ℕ} (h : m ≤ Fintype.card H) : Fin m ↪ H :=
  (Fin.castLEEmb h).trans (Fintype.equivFin H).symm.toEmbedding

def cutSupport (H : Type) [Fintype H] (m : ℕ) : Finset H :=
  if h : m ≤ Fintype.card H then univ.map (cutEmbedding H h) else univ

theorem cut_support_card (H : Type) [Fintype H] (m : ℕ) :
    (cutSupport H m).card ≤ m := by
  unfold cutSupport
  split
  · simp
  · rw [card_univ]
    omega

def cutPad (e : Fin m ↪ H) (R : Matrix H (Fin m) ℝ) : Matrix H H ℝ :=
  Matrix.of fun i => Function.extend e (R i) (0 : H → ℝ)

omit [Fintype H] in
theorem cut_pad_at (e : Fin m ↪ H) (R : Matrix H (Fin m) ℝ) (i : H) (j : Fin m) :
    cutPad e R i (e j) = R i j := e.injective.extend_apply _ _ _

omit [Fintype H] in
theorem cut_pad_out (e : Fin m ↪ H) (R : Matrix H (Fin m) ℝ) (i : H) {j : H}
    (hj : j ∉ Set.range e) : cutPad e R i j = 0 := Function.extend_apply' _ _ _ hj

theorem cut_pad_gram (e : Fin m ↪ H) (R : Matrix H (Fin m) ℝ) :
    cutPad e R * (cutPad e R)ᵀ = R * Rᵀ := by
  ext i j
  rw [Matrix.mul_apply,Matrix.mul_apply]
  symm
  apply Fintype.sum_of_injective e e.injective
  · intro a ha
    rw [cut_pad_out _ _ _ ha,zero_mul]
  intro a
  rw [transpose_apply,transpose_apply,cut_pad_at,cut_pad_at]

theorem cut_pad_mass (e : Fin m ↪ H) (R : Matrix H (Fin m) ℝ) :
    Angle.mass (cutPad e R) = Angle.mass R := by
  rw [Angle.mass,cut_pad_gram]
  rfl

theorem cut_pad_probe (e : Fin m ↪ H) (R : Matrix H (Fin m) ℝ)
    (Q : Matrix K (H × L) ℝ) (w : L → ℝ) :
    probe Q (cutPad e R) w = probe Q R w := by
  rw [probe_mass,probe_mass,Angle.mass,Angle.mass,transpose_mul,transpose_mul,
    ← Matrix.mul_assoc,Matrix.mul_assoc _ (cutPad e R) _,cut_pad_gram]
  simp only [Matrix.mul_assoc]

theorem crossed_contraction_supported (A : Y → Matrix H I ℝ) (hd : RankRoom r n)
    (hT : T.Nonempty) (hA : ∀ i, Angle.mass (A i) ≤ 1)
    (hr : listRank (fun i => flat (A i)) ≤ r) :
    ∃ U ⊆ T, ∃ R : Matrix H H ℝ, U.Nonempty ∧ Angle.mass R ≤ 1 ∧
      (∀ i j, j ∉ cutSupport H (cutWidth r n) → R i j = 0) ∧
      log ((T.card:ℝ) / U.card) ≤ (n:ℝ)^64 * log ((r:ℝ) + 1) ∧
      ∀ (L K : Type) [Fintype L] [Fintype K],
      ∀ (Q : Matrix K (H × L) ℝ) (S : Matrix L I ℝ), Contractive Q → Contractive S →
      ∀ b : Y → K → ℝ, (∀ i ∈ U, b i ⬝ᵥ b i ≤ 1) →
      (∀ i ∈ U, flat (A i * Sᵀ) = Qᵀ *ᵥ b i) →
      (∀ w : L → ℝ, w ⬝ᵥ w = 1 → probe Q R w ≤ ((cutScale n)^2)⁻¹) →
      U.card ≤ 2 * (small U A S (n:ℝ)⁻¹).card := by
  by_cases hm : cutWidth r n ≤ Fintype.card H
  · obtain ⟨U,hs,R,hu,hR,hc,hcross⟩ := crossed_contraction_cut A hd hT hA hr
    let e := cutEmbedding H hm
    refine ⟨U,hs,cutPad e R,hu,(cut_pad_mass e R).trans_le hR,?_,hc,?_⟩
    · intro i j hj
      apply cut_pad_out
      rintro ⟨a,rfl⟩
      exact hj (by rw [cutSupport,dite_eq_left hm]; exact mem_map.mpr ⟨a,mem_univ _,rfl⟩)
    intro L K _ _ Q S hQ hS b hb he hp
    exact hcross L K Q S hQ hS b hb he (fun w hw => (cut_pad_probe e R Q w).symm.trans_le
      (hp w hw))
  obtain ⟨U,hs,R,hu,hR,hc,hcross⟩ := crossed_contraction_rank A hd hT hA hr
  refine ⟨U,hs,R,hu,hR,?_,hc,?_⟩
  · intro i j hj
    exact (hj (by rw [cutSupport,dite_eq_right hm]; exact mem_univ _)).elim
  intro L K _ _ Q S hQ hS b hb he hp
  have hprice : ((cutScale n)^2)⁻¹ ≤ ((n:ℝ)^64)⁻¹ :=
    (le_add_of_nonneg_right (by positivity)).trans (cut_rank_charge r (lt_of_lt_of_le (by decide) hd.1))
  exact hcross L K Q S hQ hS b hb he (fun w hw => (hp w hw).trans hprice)

end LogRank.Jet
