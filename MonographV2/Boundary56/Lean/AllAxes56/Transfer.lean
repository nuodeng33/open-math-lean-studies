import AllAxes56.Reduce
import Ch6Upper.Plane56Exact
import Ch6Upper.Plane56AxisRatio
import Ch6Upper.Plane56AxisBoundary

/-! Recover the original uncentered degree-drop assertions on all 57 rows. -/
namespace AllAxes56
open Polynomial MultiplicationBudget Filter Topology Metric
open StructureCompetition.IsolatedGaps StructureCompetition.PencilSelection
open MF25.ChapterSix.UpperComplete Ch6Upper.Plane56.ThinError MultiplicationBudget.DropUnion
open Ch6Upper.Plane56.Axis
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

lemma low (P : ℝ[X]) (hd : P.natDegree ≤ 5) {ε : ℝ} (he : ε ≠ 0) :
    Computes (inputs ℝ) 8 (P + C ε * X^56) := by
  have hs : (C ε⁻¹ * P).natDegree ≤ 5 :=
    (natDegree_C_mul_le _ _).trans hd
  have h := (Ch6Upper.Plane56.all_five _ hs).scaleOutput ε
  rw [smul_eq_C_mul,mul_add,←mul_assoc,←map_mul,mul_inv_cancel₀ he,map_one,one_mul,add_comm] at h
  exact h

lemma read_vary (x : BoundarySpace) (ε : ℝ) :
    make (avoidDecode (vary x 56 ε)) = make (avoidDecode x) + C ε * X^56 := by
  ext i
  rw [coeff_add,coeff_C_mul,coeff_X_pow]
  by_cases h : i < 57
  · let k : Fin 57 := ⟨i,h⟩
    have a : (make (avoidDecode (vary x 56 ε))).coeff i = vary x 56 ε k := make_get _ k
    have b : (make (avoidDecode x)).coeff i = x k := make_get _ k
    rw [a,b]
    by_cases he : i = 56
    · rw [show k = 56 from Fin.ext he,vary_same,ite_eq_left he,mul_one]
    · rw [vary_other _ (show k ≠ 56 from fun e => he (congrArg Fin.val e)),
          ite_eq_right he,mul_zero,add_zero]
  · rw [make_high _ (by omega),make_high _ (by omega),
      ite_eq_right (show i ≠ 56 by omega),mul_zero,add_zero]

lemma both_vector (table : AxisTable) (x : BoundarySpace) (hx : x 56 = 0) :
    ∀ᶠ ε : ℝ in 𝓝[≠] 0, avoidDecode (vary x 56 ε) ∈ full56 := by
  by_cases h : x 55 = 0
  · let P := make (avoidDecode x)
    have hd : P.natDegree ≤ 54 := by
      refine natDegree_le_iff_coeff_eq_zero.mpr (fun i hi => ?_)
      rcases (show i = 55 ∨ i = 56 ∨ 56 < i by omega) with rfl|rfl|hi'
      · exact (make_get (avoidDecode x) (55:Fin 57)).trans h
      · exact (make_get (avoidDecode x) (56:Fin 57)).trans hx
      · exact make_high _ hi'
    have hn : ∀ᶠ ε : ℝ in 𝓝[≠] 0, ε ≠ 0 := self_mem_nhdsWithin
    have hm : ∀ᶠ ε : ℝ in 𝓝[≠] 0, Computes (inputs ℝ) 8 (P + C ε * X^56) := by
      by_cases h5 : P.natDegree ≤ 5
      · exact hn.mono fun _ he => low P h5 he
      · exact middle table P (by omega) hd
    filter_upwards [hn,hm] with ε he hc
    have ht : vary x 56 ε 56 = ε := by rw [vary_same,hx,zero_add]
    refine ⟨(make_get (avoidDecode (vary x 56 ε)) (56:Fin 57)).trans_ne
      (ht.trans_ne he),initial_iff.mp ?_⟩
    rw [read_vary]
    exact hc
  · exact approach_degree55 axis_seed x hx h

theorem both_polynomial (table : AxisTable) (P : ℝ[X]) (hd : P.natDegree ≤ 55) :
    ∀ᶠ ε : ℝ in 𝓝[≠] 0, Computes (inputs ℝ) 8 (P + C ε * X^56) := by
  let x : BoundarySpace := avoidEncode (fun i : Fin 57 => P.coeff i.val)
  have hx : x 56 = 0 := coeff_eq_zero_of_natDegree_lt (show P.natDegree < 56 by omega)
  have he : make (avoidDecode x) = P := by
    ext i
    by_cases hi : i < 57
    · exact make_get (avoidDecode x) ⟨i,hi⟩
    · rw [make_high _ (by omega),coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < i)]
  filter_upwards [both_vector table x hx] with ε hε
  have h := initial_iff.mpr hε.2
  rw [read_vary,he] at h
  exact h

theorem both_signs (table : AxisTable) (P : ℝ[X]) (hd : P.natDegree ≤ 55) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, ε ≠ 0 → |ε| < δ →
        Computes (inputs ℝ) 8 (P + C ε * X^56) := by
  obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhdsWithin_iff.mp (both_polynomial table P hd)
  refine ⟨δ,hδ,fun ε he h => hs ⟨?_,he⟩⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero]
  exact h

theorem strict_distance (table : AxisTable) (x : BoundarySpace) (hx : x 56 ≠ 0) :
    infDist x (completed full56) < |x 56| := by
  let y := vary x 56 (-(x 56))
  have hy : y 56 = 0 := by unfold y; rw [vary_same,add_neg_cancel]
  obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhdsWithin_iff.mp (both_vector table y hy)
  obtain ⟨b,hb,hb'⟩ := exists_between (lt_min hδ (abs_pos.mpr hx))
  have hbd := lt_of_lt_of_le hb' (min_le_left ..)
  have hbx := lt_of_lt_of_le hb' (min_le_right ..)
  obtain ⟨ε,he,hd⟩ : ∃ ε : ℝ, |ε| = b ∧ |-(x 56) + ε| < |x 56| := by
    rcases lt_or_gt_of_ne hx with hn|hp
    · rw [abs_of_neg hn] at hbx
      refine ⟨-b,by rw [abs_neg,abs_of_pos hb],?_⟩
      rw [abs_of_neg hn,abs_of_pos (by linarith : 0 < -(x 56) + -b)]
      linarith
    · rw [abs_of_pos hp] at hbx
      refine ⟨b,abs_of_pos hb,?_⟩
      rw [abs_of_pos hp,abs_of_neg (by linarith : -(x 56) + b < 0)]
      linarith
  have hin : avoidDecode (vary y 56 ε) ∈ full56 := by
    refine hs ⟨?_,show ε ≠ 0 from abs_pos.mp (by rw [he]; exact hb)⟩
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,he]
    exact hbd
  have hm : vary y 56 ε ∈ completed full56 := subset_closure (s:=lift full56) hin
  apply lt_of_le_of_lt (infDist_le_dist_of_mem hm)
  rw [dist_comm,dist_eq_norm,show vary y 56 ε = vary x 56 (-(x 56) + ε) by
        simp only [y,vary,add_smul,add_assoc],vary,add_sub_cancel_left,norm_smul,PiLp.norm_single]
  rw [norm_one,mul_one,Real.norm_eq_abs]
  exact hd

#print axioms both_signs
#print axioms strict_distance
end
end AllAxes56
