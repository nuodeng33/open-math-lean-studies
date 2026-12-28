module

public import AffineB.Open

/-! The affine expression is monic and centered even on the excluded hypersurface. -/
@[expose] public section
namespace MultiplicationBudget.AffineB
open Polynomial OrderedB
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 1800000

variable {R : Type} [CommRing R] [Nontrivial R]

lemma octic_top (w : Labels R) : Centered (octic w) 8 := by
  have ht : Centered (X^8 : R[X]) 8 := by
    simpa only [← pow_add] using
      (centered_X_four (R := R)).mul centered_X_four
  unfold octic
  repeat' apply Centered.add
  · exact ht
  all_goals try unfold lin4 lin2
  all_goals
    apply lt_of_le_of_lt _ (by decide : 7 < 8)
    apply Nat.succ_le_succ
    compute_degree!

lemma twelfth_top (w : Labels R) : Centered (twelfth w) 12 := by
  have ht : Centered (X^12 : R[X]) 12 := by
    simpa only [← pow_add] using
      ((centered_X_four (R := R)).mul centered_X_four).mul centered_X_four
  unfold twelfth
  repeat' apply Centered.add
  · exact ht
  all_goals try unfold lin4 lin2
  all_goals
    apply lt_of_le_of_lt _ (by decide : 11 < 12)
    apply Nat.succ_le_succ
    compute_degree!

lemma F_top (w : Labels R) : Centered (F w) 32 := by
  have ho := octic_top w
  have ht := twelfth_top w
  have hc (a : R) : (C a * octic w).natDegree ≤ 8 :=
    (natDegree_C_mul_le ..).trans ho.degree.le
  have j₁ : (adj w).natDegree ≤ 4 := by unfold adj lin4 lin2;compute_degree!
  have j₂ : (term w).natDegree ≤ 4 := by unfold term lin4 lin2;compute_degree!
  have j₃ : (residual w).natDegree ≤ 4 := by unfold residual lin4 lin2;compute_degree!
  have ha := (ht.add (q := C (w 5) * octic w) (by have := hc (w 5);omega)).add
    (q := adj w) (by omega)
  have hb := (ho.mul ha).add (q := term w) (by omega)
  exact ((ht.mul hb).add (by have := hc (w 10);omega)).add (by omega)

lemma output_iff (w y : Labels R) :
    F w = NormalB.target y ↔ values (F w) = y := by
  refine ⟨fun e => e.symm ▸ values_target y,fun e => ?_⟩
  rw [← e,NormalB.centered_series (F_top w)]

end
end MultiplicationBudget.AffineB
