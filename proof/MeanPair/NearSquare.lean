module

public import MeanPair.RootRows

/-! MEAN-PAIR. Both factor weights can be made arbitrarily large, with the correct real signs. -/
@[expose] public section
namespace MultiplicationBudget.MeanPair
open Polynomial ABCCommon Topology Filter Set
noncomputable section

variable {m n k i : ℕ} {M D S T L A U V p q : ℝ[X]}

variable {a b d e u v w z μ : ℝ} {H Y r f g P Q : ℝ[X]}

def squareTarget (L P Q : ℝ[X]) (t : ℝ) := L^2 + C (2*t)*Q - C (t^2)*P

lemma squareTarget_coeff (L P Q : ℝ[X]) (t : ℝ) (k : ℕ) :
    (squareTarget L P Q t).coeff k = (L^2).coeff k + (2*t)*Q.coeff k - t^2*P.coeff k := by
  rw [squareTarget,coeff_sub,coeff_add,coeff_C_mul,coeff_C_mul]

lemma squareTarget_cap (hl : Centered 4 L) (hp : P.natDegree ≤ 6) (hq : Q.natDegree ≤ 6)
    (t : ℝ) : (squareTarget L P Q t).natDegree ≤ 8 ∧ (squareTarget L P Q t).coeff 7 = 0 := by
  refine ⟨(natDegree_sub_le ..).trans (max_le
      ((natDegree_add_le ..).trans (max_le hl.toTop.square.cap
        ((natDegree_C_mul_le ..).trans (hq.trans (by decide)))))
      ((natDegree_C_mul_le ..).trans (hp.trans (by decide)))),?_⟩
  rw [squareTarget_coeff,(quart_square 0 hl).2.1,coeff_eq_zero_of_natDegree_lt
    (hp.trans_lt (by decide : 6 < 7)),coeff_eq_zero_of_natDegree_lt
    (hq.trans_lt (by decide : 6 < 7))]
  ring

lemma squareTarget_continuous (H L P Q : ℝ[X]) :
    Continuous (fun t => residualRows H (squareTarget L P Q t)) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp only [residualRows,squareTarget_coeff] <;> norm_num <;> fun_prop

theorem near_square (hh : Centered 8 H) (hl : Centered 4 L)
    (hp : P.natDegree ≤ 6) (hq : Q.natDegree ≤ 6)
    (hr : residue H (L.coeff 2) (L.coeff 1) ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝 0, ∃ Z ∈ E, squareTarget L P Q t-Z^2 ∈ addRow E H := by
  have hd := (squareTarget_continuous H L P Q).continuousAt (x := 0)
  have eq : residualRows H (squareTarget L P Q 0) =
      squareRows H 1 (L.coeff 2) (L.coeff 1) := by
    simpa only [squareTarget,mul_zero,map_zero,zero_mul,zero_pow (by decide : 2 ≠ 0),
      add_zero,sub_zero] using (quart_square H hl).2.2
  have he := positive_root hr
  rw [←eq] at he
  filter_upwards [hd.eventually he] with t ht
  obtain ⟨s,hs,hs'⟩ := ht
  obtain ⟨hy,hy'⟩ := squareTarget_cap hl hp hq t
  exact recover_square hh hy hy' hs hs'

end
end MultiplicationBudget.MeanPair
