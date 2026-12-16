import ParityChartB1Obstructions

/-! Integer coefficient residues of every actual positive/full pair. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed

theorem actual_P_mod (m : Choice) : (intP m:PR)=(intG:PR) := by
  rw [intP,intG,←primeDot_cast,←primeDot_cast]
  simp only [gActual,common_prime_gradient]

theorem actual_Q_mod (m : Choice) : (intQ m:PR)=0 := by
  rw [intQ,←primeDot_cast,common_prime_gradient,reduce_eActual,primeDot_smul_right,
    prime_perpendicular.2.2,mul_zero]

theorem word_residues {b : OrthonormalBasis (Fin 3) ℝ E3} {k : ℕ}
    (w : Fin k → OpenMasks b) (j : ℕ) :
    (wordP w j:PR)=(intG:PR) ∧ (wordQ w j:PR)=0 :=
  ⟨actual_P_mod (pairedLetter w j),actual_Q_mod (pairedLetter w j)⟩

theorem intP_difference (m n : Choice) :
    intP m-intP n=Length827Grid.D*intDot gActual (dgDifference m n) := by
  have h : intDot (dgForce m) gActual-intDot (dgForce n) gActual =
      intDot (dgForce m-dgForce n) gActual := by
    simp only [intDot,Prod.fst_sub,Prod.snd_sub]
    ring
  rw [intP,intP,h,dg_difference_eq]
  simp only [intDot,dgDifference,Prod.smul_mk,zsmul_eq_mul,Int.cast_id]
  ring

theorem word_integral_gaps {b : OrthonormalBasis (Fin 3) ℝ E3} {k : ℕ}
    (w : Fin k → OpenMasks b) (j : ℕ) :
    Length827Grid.D ∣ wordP w j-intG ∧ Length827Grid.D ∣ wordQ w j := by
  let m := pairedLetter w j
  have h0 : intQ Length827Bridge.full=0 := eActual_orthogonal.2
  have hq := intQ_difference m Length827Bridge.full
  rw [h0,sub_zero] at hq
  exact ⟨⟨_,intP_difference m Length827Bridge.full⟩,⟨_,hq⟩⟩

theorem actual_firstQ_quot_nonzero {b : OrthonormalBasis (Fin 3) ℝ E3} {k l : ℕ}
    (w : Fin k → OpenMasks b) (u : Fin l → OpenMasks b) (hk : 0<k) (hl : 0<l)
    (h : w ⟨0,hk⟩≠u ⟨0,hl⟩) :
    (↑((wordQ w 0-wordQ u 0)/Length827Grid.D) : PR)≠0 := by
  rw [wordQ,wordQ,pairedLetter_first w hk,pairedLetter_first u hl,
    intQ_difference,Int.mul_ediv_cancel_left _ (by norm_num [Length827Grid.D])]
  exact different_mask_eActual h

#print axioms word_residues
#print axioms word_integral_gaps
#print axioms actual_firstQ_quot_nonzero
#print axioms intP_difference


end MAIS.CoinLine.ParityChart
