import ParityChartC7Graph

/-! # Pointwise block tests for the two nontrivial C.7 cone fields. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
open MAIS.CoinLine.Parity.History

theorem graph_base_lower {M ν e C : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C)
    {P : Tangent} {A : Slope} (hA : smallSlope M A e)
    (hB : ∀ v, ν*wBase M v ≤ wBase M (base P 0 v))
    (hColumn : wBase M (P (1,0)).2≤C) (v : Base) :
    (ν-C*e)*wBase M v ≤ wBase M (base P A v) := by
  have he : base P 0 v = base P A v-(A v) • (P (1,0)).2 := by
    conv_rhs => rw [base_graph_split]
    rw [add_sub_cancel_left]
  have ht := wBase_sub hM (base P A v) ((A v) • (P (1,0)).2)
  rw [←he,wBase_smul] at ht
  have hn : |A v| * wBase M (P (1,0)).2 ≤ C*(e*wBase M v) :=
    (mul_le_mul_of_nonneg_left hColumn (abs_nonneg (A v))).trans (by
      rw [mul_comm (|A v|) C]
      exact mul_le_mul_of_nonneg_left (hA v) hC)
  nlinarith [hB v]

theorem graph_read_upper {M e T C : ℝ} (hT : 0 ≤ T)
    {P : Tangent} {A : Slope} (hA : smallSlope M A e)
    (h0 : |(P (1,0)).1| ≤ T) (hB : ∀ v, |(P (0,v)).1| ≤ C*wBase M v)
    (v : Base) : |(P (A v,v)).1| ≤ (T*e+C)*wBase M v := by
  rw [graph_derivative_split]
  simp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,add_mul]
  apply add_le_add _ (hB v)
  refine (mul_le_mul_of_nonneg_left h0 (abs_nonneg _)).trans ?_
  rw [mul_comm _ T,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hA v) hT

theorem cone_blocks {M ν γ C B H θ r t R T : ℝ}
    (hM : 0 < M) (hν : 0 < γ) (hC : 0 ≤ C) (hB : 0 ≤ B) (hH : 0 ≤ H)
    (hθ : 0 ≤ θ) (hT : 0 ≤ T) (hr : 0 ≤ r) (hrt : r ≤ t) (htR : t ≤ R)
    (hRoom : γ ≤ ν-B*(H*R)) (hGrow : T*H+C ≤ γ*(H*θ))
    {P : Tangent} {A : Slope} (hA : smallSlope M A (H*t))
    (hBase : ∀ v, ν*wBase M v≤wBase M (base P 0 v))
    (hColumn : wBase M (P (1,0)).2 ≤ B)
    (h0 : |(P (1,0)).1| ≤ T)
    (hd : ∀ v, |(P (0,v)).1| ≤ (C*r)*wBase M v) :
    (base P A).det ≠ 0 ∧
      ∃ A', P.comp (graph A)=(graph A').comp (base P A) ∧ smallSlope M A' (H*(t*θ)) := by
  have ht : 0 ≤ t := hr.trans hrt
  have hg : γ ≤ ν-B*(H*t) := hRoom.trans
    (sub_le_sub_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htR hH) hB) ν)
  have hL (v : Base) : γ*wBase M v ≤ wBase M (base P A v) :=
    (mul_le_mul_of_nonneg_right hg (wBase_nonneg _ _)).trans
      (graph_base_lower hM.le hB hA hBase hColumn v)
  have hb : T*(H*t)+C*r ≤ γ*(H*(t*θ)) := by
    have h : C*r ≤ C*t := mul_le_mul_of_nonneg_left hrt hC
    have h' := mul_le_mul_of_nonneg_right hGrow ht
    nlinarith
  exact ⟨weighted_base_det hM hν hL,
    weighted_graph_step hM hν (by positivity) hL (graph_read_upper hT hA h0 hd) hb⟩

theorem cone_blocks_invertible {M ν γ B H R : ℝ}
    (hM : 0 < M) (hγ : 0 < γ) (hB : 0 ≤ B) (hRoom : γ ≤ ν-B*(H*R))
    {P : Tangent} {A : Slope} (hA : smallSlope M A (H*R))
    (hBase : ∀ v, ν*wBase M v≤wBase M (base P 0 v))
    (hColumn : wBase M (P (1,0)).2≤B) : (base P A).det ≠ 0 :=
  weighted_base_det hM hγ (fun v => (mul_le_mul_of_nonneg_right hRoom
    (wBase_nonneg _ _)).trans (graph_base_lower hM.le hB hA hBase hColumn v))

#print axioms cone_blocks
#print axioms cone_blocks_invertible


end MAIS.CoinLine.ParityChart
