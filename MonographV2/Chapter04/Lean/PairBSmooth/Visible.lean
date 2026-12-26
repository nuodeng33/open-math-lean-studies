module

public import PairBSmooth.Control

/-! PAIR-CHARTS. The original readouts incur only the head correction and the bounded cost of changing visible coordinates. -/
@[expose] public section
namespace MultiplicationBudget.PairBSmooth
open Filter Topology Set ABCCommon Polynomial
noncomputable section

open PairB PairBReal PairPrefix PairBBound PairLaurent Metric

variable {u : Ordinary} {G D : ℝ[X]} {K : Set Ordinary}

def slice (u : Ordinary) :=
  Head 20 (fromVec 20 u.1) ∧ Head 12 (fromVec 12 u.2)

lemma on_slice (h : slice u) : regular u := ⟨by rw [h.1.top];exact one_ne_zero,
  by rw [h.2.top];exact one_ne_zero⟩

lemma eta_eq (hg : Head 20 G) (hd : Head 12 D) :
    eta (vec 20 G,vec 12 D) =
      |errorB G D| + minimum (PairBReal.recover (corrected G D) D) := by
  simp only [eta,rawError,dataB,compute,partner,fromVec_vec hg.degree.le,fromVec_vec hd.degree.le,
    normal_fixed hg,normal_fixed hd]

lemma error_zero (hg : Head 20 G) (hd : Head 12 D) :
    eta (vec 20 G,vec 12 D) = 0 ↔ (vec 20 G,vec 12 D) ∈ closure (joint 20 12 Pair) := by
  let z := PairBReal.recover (corrected G D) D
  obtain ⟨v,hv⟩ := minimum_attained z
  have he : 0 ≤ minimum z := (cost_nonneg _ _).trans_eq hv.symm
  rw [eta_eq hg hd,add_eq_zero_iff_of_nonneg (abs_nonneg _) he,abs_eq_zero,minimum_zero,
    joint_iff hg hd,head_B]
  exact and_congr_right fun h => by simp [z,corrected,h]

lemma vec_back {n : ℕ} (x : PairPrefix.Coeff n) : vec n (fromVec n x) = x := by
  funext i;exact fromVec_get n x i

def e15 : Ordinary := (vec 20 (X^15),0)

lemma rendered_distance (h : slice u) :
    dist (encode u) (encode (render (dataB u,extra u))) = |rawError u| * ‖encode e15‖ := by
  have he : render (dataB u,extra u) = u + rawError u • e15 := by
    rw [render_exact (on_slice h)]
    unfold corrected
    change (vec 20 (compute u+C (rawError u)*X^15),vec 12 (partner u)) = _
    rw [compute,partner,normal_fixed h.1,normal_fixed h.2,vec_back]
    apply Prod.ext
    · funext i
      simp [e15,vec,coeff_C_mul,fromVec_get]
    simp [e15]
  rw [he,map_add,map_smul,dist_eq_norm,show encode u-(encode u+rawError u • encode e15) =
    -(rawError u • encode e15) by abel,norm_neg,norm_smul,Real.norm_eq_abs]

lemma jB_le (v : Ordinary) (hv : v ∈ closure (joint 20 12 Pair)) :
    jB u ≤ dist (encode u) (encode v) := by
  have hh := image_closure_subset_closure_image encode.continuous (mem_image_of_mem _ hv)
  rw [jB,←infDist_closure]
  exact infDist_le_dist_of_mem hh

theorem transfer_cost (hK : IsCompact K) (hs : ∀ u ∈ K, slice u) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ u ∈ K, ∀ z : Data, criterion z → dist z (dataB u) ≤ 1 →
      jB u ≤ L*(eta u+dist z (dataB u)) := by
  obtain ⟨L,hL,h⟩ := compact_control hK (fun u hu => on_slice (hs u hu))
  refine ⟨max L ‖encode e15‖,hL.trans (le_max_left ..),?_⟩
  intro u hu z hz hd
  have hj := jB_le (u := u) _ (render_lift (on_slice (hs u hu)) hz)
  refine (hj.trans (dist_triangle _ (encode (render (dataB u,extra u))) _)).trans ?_
  rw [rendered_distance (hs u hu),dist_comm (encode (render (dataB u,extra u))),mul_add]
  obtain ⟨v,hv⟩ := minimum_attained (dataB u)
  have hm : |rawError u| ≤ eta u := by
    rw [eta,hv]
    exact le_add_of_nonneg_right (cost_nonneg ..)
  rw [mul_comm |rawError u|]
  exact add_le_add (mul_le_mul (le_max_right ..) hm (abs_nonneg _) (hL.trans (le_max_left ..)))
    ((h _ hu _ hd).trans (mul_le_mul_of_nonneg_right (le_max_left ..) dist_nonneg))

end
end MultiplicationBudget.PairBSmooth
