import ParityHistCone
noncomputable section
namespace MAIS.CoinLine.Parity.History
open Set Metric Finset
variable {ι : Type} {D : Dynamics ι} {n : ℕ} {r s : ℝ} {y : Plane}
  {w : Fin n → ι} {z : ListOf n}

open Real
variable {C κ : ℝ}

def budget (G : Cone D) (C κ : ℝ) := stepPrice G C κ / (1-D.θ)

theorem budget_nn (G : Cone D) (c : InverseControl D C κ) :
    0 ≤ budget G C κ := div_nonneg (mul_nonneg G.hK (add_nonneg (width_nn c) G.hH))
      (sub_pos.mpr G.contraction).le

theorem price_step (G : Cone D) (C κ r : ℝ) (i : ℕ) :
    stepPrice G C κ * scaleAt G r i + budget G C κ * (r - scaleAt G r i) =
      budget G C κ * (r - scaleAt G r (i+1)) := by
  have hh : budget G C κ * (1-D.θ) = stepPrice G C κ :=
    div_mul_cancel₀ _ (sub_pos.mpr G.contraction).ne'
  unfold scaleAt
  rw [pow_succ]
  have he := congrArg (fun v : ℝ => v * (r*D.θ^i)) hh
  dsimp only at he
  linarith

theorem log_det_step {B B' H H' : Endo} (hb : B.det ≠ 0) (hb' : B'.det ≠ 0)
    (hh : H.det ≠ 0) (hh' : H'.det ≠ 0) :
    |log (B.comp H).det - log (B'.comp H').det| ≤
      |log B.det - log B'.det| + |log H.det - log H'.det| := by
  rw [det_mul,det_mul,log_mul hb hh,log_mul hb' hh',add_sub_add_comm]
  exact abs_add_le _ _

theorem propagated (L : Local D) (G : Cone D) (c : InverseControl D C κ)
    (e : EndData D r s y) {x : ListOf n} (h : path D w r s y x) (h' : path D w 0 s y z)
    (j : Fin (n+1)) :
    ∃ (A : Slope) (U V : Endo), smallSlope G.M A (G.H * scaleAt G r j.val) ∧
      carries D w r (x 0).2 j A U ∧ carries D w 0 (z 0).2 j 0 V ∧ U.det ≠ 0 ∧ V.det ≠ 0 ∧
      |log U.det - log V.det| ≤ budget G C κ * (r - scaleAt G r j.val) := by
  induction j using Fin.induction with
  | zero =>
    refine ⟨0,.id ℝ Base,.id ℝ Base,?_,carries_zero ..,carries_zero ..,
      by rw [det_refl];exact one_ne_zero,by rw [det_refl];exact one_ne_zero,?_⟩
    · simp only [scaleAt,Fin.val_zero,pow_zero,mul_one]
      exact small_zero (mul_nonneg G.hH e.hr.1)
    · simp [scaleAt]
  | succ i ih =>
    obtain ⟨A,U,V,ha,hu,hv,hdu,hdv,hb⟩ := ih
    let t := scaleAt G r i.castSucc.val
    have hxi := h.1 i.castSucc
    have hzi := h'.1 i.castSucc
    have hz0 := (path_zero L (zero_end e) h' i.castSucc).1
    have ht : t ∈ Icc (x i.castSucc).1 D.R :=
      ⟨(path_bounds L e h i.castSucc).1.2.trans (scale_bounds G e _).1,
        (scale_bounds G e _).2⟩
    obtain ⟨B,hB,hB'⟩ := G.advance (w i) _ hxi t ht A ha
    have hb1 := G.invertible (w i) _ hxi A
      (small_mono ha (mul_le_mul_of_nonneg_left ht.2 G.hH))
    have hb2 := G.invertible (w i) _ hzi 0 (small_zero (mul_nonneg G.hH D.hR.le))
    refine ⟨B,_,_,?_,carries_next h hu (G.diff _ _ hxi) hB,
      carries_next h' hv (G.diff _ _ hzi) (G.flat _ _ hzi hz0),
      by rw [det_mul];exact mul_ne_zero hb1 hdu,
      by rw [det_mul];exact mul_ne_zero hb2 hdv,?_⟩
    · rw [show scaleAt G r i.succ.val = t * D.θ by
        simp only [scaleAt,t,Fin.val_succ,pow_succ,←mul_assoc]; rfl]
      exact hB'
    · exact (log_det_step hb1 hb2 hdu hdv).trans ((add_le_add
        (step_estimate L G c e h h' i.castSucc (w i) ha) hb).trans_eq
        (price_step G C κ r i.val))

end MAIS.CoinLine.Parity.History

