module

public import LogRank.ScaledTests

/-! Move a measured split through an arbitrary later enlargement. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Rounds

open Finset Matrix Real Filter
variable {I X Y Z L : Type} {b n k d t m c r j : ℕ}

open Jet Compression
open scoped Classical
variable {V V' : Type} [Fintype Z] [Fintype I] [Fintype V] [Fintype V']
    {z : X → Z → ℝ} {z' : X → V → ℝ} {z'' : X → V' → ℝ}
    {T U : X → Finset Y}

open Square


variable {R : X → Square.Op Z d} {P : X → Y → Matrix (Key Z d) I ℝ}

theorem safe_zero (he : ∀ x y, E (d := d) z x * P x y = 0) :
    SafeRead (Recoding.refl z d) P U 0 b := by
  intro x y _ A _ H _ _ s hs _
  rw [Nat.eq_zero_of_le_zero hs,measure_zero z x _ _ (he x y)]
  exact mul_nonneg (slotCost_nn _ _) (Angle.mass_nn _)

theorem safe_succ {e : Recoding (widen ((2:ℝ) • z) R (liftSize b)) z' d}
    (he : ∀ x y, E (d := d) z x * P x y = 0) (hg : NextTest z R b P U)
    (h : SafeRead e (remnant z R b P) U t b) :
    SafeRead ((expand z R (liftSize b)).chain e) P U (t+1) b := by
  intro x y hy A hA H hc hp s hs hs'
  cases s with
  | zero =>
    rw [measure_zero z x _ _ (he x y)]
    exact mul_nonneg (slotCost_nn _ _) (Angle.mass_nn _)
  | succ s =>
    have hsa : (s:ℝ) ≤ A := (Nat.cast_le.mpr (Nat.le_succ s)).trans hs'
    have hh := h x y hy A hA H hc hp s (by omega) hsa
    have hc' := scale_contract H hc hA
    obtain ⟨_,_,hp'⟩ := e.restrict _ x hc' hp
    have hh' : e.opᵀ * (damp V d A * H) = damp (W Z d) d A * (e.opᵀ * H) := by
      rw [← Matrix.mul_assoc,e.commutes,Matrix.mul_assoc]
    rw [hh'] at hp' hh
    have hco : Moment.Contractive e.op := e.energy
    have hcm : Moment.Contractive (e.opᵀ * H) := by
      intro v
      rw [Moment.test,← mulVec_mulVec]
      exact (hco.trans _).trans (hc _)
    change Square.measure ((e.op * (J Z d * damp Z d 2))ᵀ * (damp V d A * H))
      (P x y) (s+1) ≤ _
    rw [transpose_mul,Matrix.mul_assoc,hh',transpose_mul,damp_symm,Matrix.mul_assoc]
    apply (scale_move z R (liftSize b) x _ (e.opᵀ * H) hA s hsa hcm hp' (hg x y hy)).trans
    have hc'' := adv_mass_left hco.trans H
    apply le_trans (mul_le_mul_of_nonneg_left (add_le_add hh
      (mul_le_mul_of_nonneg_left hc'' (sq_nonneg _))) (by norm_num : (0:ℝ) ≤ 2))
    rw [← add_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (slotCost_next t b) (Angle.mass_nn H)

end LogRank.Rounds
