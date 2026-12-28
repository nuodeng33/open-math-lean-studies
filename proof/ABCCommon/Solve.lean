module

public import ABCCommon.Lower

/-! Real fourth-gate residual solve in the full old space, with no restriction on the requested rows. -/
@[expose] public section
namespace MultiplicationBudget.ABCCommon
open Polynomial
noncomputable section

variable {P Q D F G M N H T f g p q x y w : ℝ[X]} {n m j k : ℕ} {V W : Space ℝ}
  {a b c d e : ℝ}

variable {Y : ℝ[X]}

def residualRows (H Y : ℝ[X]) : Fin 3 → ℝ :=
  ![Y.coeff 6-Y.coeff 8*H.coeff 6,Y.coeff 5-Y.coeff 8*H.coeff 5,
    Y.coeff 3-Y.coeff 8*H.coeff 3]

lemma realize_lower (hm : H.Monic) (hd : H.natDegree = 8) (hz : H.coeff 7 = 0)
    (hy : Y.natDegree ≤ 8) (h7 : Y.coeff 7 = 0)
    (v : Fin 3 → ℝ) (hw : lowerMatrix H d e v = residualRows H Y) :
    Y-shiftRows (v 0) (v 1) (v 2)*quart d e ∈ addRow E H := by
  let f := shiftRows (v 0) (v 1) (v 2) * quart d e
  have hf : f.natDegree ≤ 8 := by unfold f shiftRows quart;compute_degree!
  have h6 := congrFun hw 0
  have h5 := congrFun hw 1
  have h3 := congrFun hw 2
  simp [lowerMatrix,residualRows] at h6 h5 h3
  let t := Y.coeff 8-v 0
  have low : Y-f-C t*H ∈ E := by
    have ht := natDegree_C_mul_le t H
    apply low_rows ((natDegree_sub_le ..).trans
      (max_le ((natDegree_sub_le ..).trans (max_le hy hf)) (ht.trans hd.le)))
    all_goals simp only [f,t,shift_expansion,coeff_sub,coeff_add,coeff_C_mul,coeff_X_pow]
    all_goals norm_num [top_eight hm hd,h7,hz]
    all_goals linarith only [h6,h5,h3]
  simpa [f,addRow] using (addRow E H).add_mem (oldRow low) (cMul t (newRow E H))

theorem lower_solve (hm : H.Monic) (hd : H.natDegree = 8) (hz : H.coeff 7 = 0)
    (hr : residue H d e ≠ 0) (hy : Y.natDegree ≤ 8) (h7 : Y.coeff 7 = 0) :
    ∃ f ∈ E, Y-f*quart d e ∈ addRow E H :=
  ⟨_,shiftRows_mem _ _ _,realize_lower hm hd hz hy h7 _ (lower_right hr _)⟩

theorem fourth (hm : H.Monic) (hd : H.natDegree = 8) (hz : H.coeff 7 = 0)
    (hr : residue H d e ≠ 0) (hy : Y.natDegree ≤ 8) (h7 : Y.coeff 7 = 0) :
    Grow 4 (addRow (addRow E H) (H*quart d e - Y)) := by
  obtain ⟨f,hf,low⟩ := lower_solve hm hd hz hr hy h7
  have eq : (H-f)*quart d e-(H*quart d e-Y) ∈ addRow E H := by
    rw [sub_mul,sub_sub_sub_cancel_left];exact low
  rw [← sameRow eq]
  exact (three hm hd hz).step ((addRow E H).sub_mem (newRow _ _) (oldRow hf))
    (oldRow (quartE _ _))

end
end MultiplicationBudget.ABCCommon
