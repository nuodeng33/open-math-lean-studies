module

public import Ch4.Projected
public import Ch4.Sharp
public import PairBSmooth.Upper

@[expose] public section

/-! Chapter 4 §4.6. The original coefficient norm on either component is
Euclidean. The exterior norm is the Euclidean norm of its three coordinates.
The approximating pair is not restricted to be monic or centered. -/
namespace MultiplicationBudget.BUniform
open Set Metric PairB PairBBound ABCCommon PairBReal PairPrefix
noncomputable section

def B := 1+‖RegularB.eucl.toContinuousLinearMap‖

theorem B_pos : 1 ≤ B := le_add_of_nonneg_right (norm_nonneg _)

theorem exterior_norm (v w : Triple) :
    ‖RegularB.exterior v w‖ = wedge v w := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (wedge_nonnegative ..)).mpr
    intro i
    rw [Real.norm_eq_abs]
    fin_cases i
    · exact minor_bound v w 0 1
    · exact minor_bound v w 0 2
    exact minor_bound v w 1 2
  have h (i : Fin 3) := coord_norm (RegularB.exterior v w) i
  have h₁ : |minor v w 0 1| ≤ ‖RegularB.exterior v w‖ := h 0
  have h₂ : |minor v w 0 2| ≤ ‖RegularB.exterior v w‖ := h 1
  have h₃ : |minor v w 1 2| ≤ ‖RegularB.exterior v w‖ := h 2
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro j
  rw [Real.norm_eq_abs]
  have hs (i j : Fin 3) : |minor v w i j| = |minor v w j i| := abs_sub_comm _ _
  fin_cases i <;> fin_cases j <;> first
    | exact h₁
    | exact h₂
    | exact h₃
    | exact (hs _ _).trans_le h₁
    | exact (hs _ _).trans_le h₂
    | exact (hs _ _).trans_le h₃
    | simp [minor]

theorem loss_compare (z : Data) (v : Angle) :
    cost z v ≤ RegularB.loss z v.val ∧ RegularB.loss z v.val ≤ B*cost z v := by
  let a := |v.1.2*z.2.1 2+v.1.1*z.1 4| + |v.1.2*z.2.1 3+v.1.1*z.1 7|
  let w := RegularB.exterior (x z) (hom z v.1.1 v.1.2)
  have he : cost z v = a + ‖w‖ := by rw [show ‖w‖ = _ from exterior_norm ..]; rfl
  rw [he]
  change a + ‖w‖ ≤ a + ‖RegularB.eucl w‖ ∧
    a + ‖RegularB.eucl w‖ ≤ B*(a + ‖w‖)
  have hA : 0 ≤ a := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hl : ‖w‖ ≤ ‖RegularB.eucl w‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => PiLp.norm_apply_le (RegularB.eucl w) i
  refine ⟨add_le_add_right hl _,?_⟩
  rw [mul_add]
  exact add_le_add (le_mul_of_one_le_left hA B_pos)
    ((RegularB.eucl.toContinuousLinearMap.le_opNorm w).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)))

theorem minimum_compare (z : Data) :
    minimum z ≤ sInf (RegularB.loss z '' circle) ∧
      sInf (RegularB.loss z '' circle) ≤ B*minimum z := by
  obtain ⟨v,hv,he,hm⟩ := RegularB.loss_min z
  obtain ⟨w,hw⟩ := minimum_attained z
  refine ⟨(minimum_le z ⟨v,hv⟩).trans (((loss_compare z ⟨v,hv⟩).1).trans_eq he),?_⟩
  rw [hw,←he]
  exact (hm _ w.property).trans (loss_compare z w).2

theorem pair_upper {K : Set Ordinary} (hK : IsCompact K) (h : ∀ u ∈ K, PairBSmooth.slice u) :
    ∃ M : ℝ, 0 < M ∧ ∀ u ∈ K,
      PairBSmooth.jB u ≤ M * Real.sqrt (PairBSmooth.eta u) := by
  apply PairBSmooth.upper_of_projection hK h
  have hk : IsCompact (PairBSmooth.dataB '' K) :=
    hK.image_of_continuousOn (fun u hu =>
      (PairBSmooth.smooth_data (PairBSmooth.on_slice (h u hu))).continuousAt.continuousWithinAt)
  obtain ⟨C,hC,hr⟩ := projected hk
  refine ⟨C,hC,?_⟩
  intro u hu hs
  exact hr _ (mem_image_of_mem _ hu) _ (PairBSmooth.error_nonneg u)
    (le_add_of_nonneg_left (abs_nonneg _)) hs

theorem eta_compare {G D : Polynomial ℝ} (hg : Head 20 G) (hd : Head 12 D) :
    PairBSmooth.eta (vec 20 G,vec 12 D) ≤ RegularB.eta G D ∧
      RegularB.eta G D ≤ B * PairBSmooth.eta (vec 20 G,vec 12 D) := by
  obtain ⟨hl,hu⟩ := minimum_compare (recover (PairLaurent.corrected G D) D)
  rw [PairBSmooth.eta_eq hg hd,RegularB.eta,mul_add]
  exact ⟨add_le_add le_rfl hl,
    add_le_add (le_mul_of_one_le_left (abs_nonneg _) B_pos) hu⟩

/-- Uniform two-sided bound through the infinite position. Every
approximating pair uses a common five-multiplication program with the
degree caps imposed before taking the Euclidean infimum. -/
theorem published_uniform_error {K : Set Ordinary} (hK : IsCompact K)
    (h : ∀ u ∈ K, PairBSmooth.slice u) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ G D : Polynomial ℝ, Head 20 G → Head 12 D →
      (vec 20 G,vec 12 D) ∈ K →
      c*RegularB.eta G D ≤ RegularB.cost (vec 20 G,vec 12 D) ∧
      RegularB.cost (vec 20 G,vec 12 D) ≤ C*Real.sqrt (RegularB.eta G D) := by
  obtain ⟨L,hL,hl⟩ := PairBSmooth.lower_bound hK (fun u hu => PairBSmooth.on_slice (h u hu))
  obtain ⟨C,hC,hu⟩ := pair_upper hK h
  have hb := zero_lt_one.trans_le B_pos
  refine ⟨L/B,C,div_pos hL hb,hC,?_⟩
  intro G D hG hD hk
  obtain ⟨h₁,h₂⟩ := eta_compare hG hD
  constructor
  · refine (mul_le_mul_of_nonneg_left h₂ (div_pos hL hb).le).trans ?_
    rw [←mul_assoc,div_mul_cancel₀ _ hb.ne']
    exact hl _ hk
  exact (hu _ hk).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h₁) hC.le)

#print axioms B
#print axioms B_pos
#print axioms exterior_norm
#print axioms loss_compare
#print axioms minimum_compare
#print axioms pair_upper
#print axioms eta_compare
#print axioms published_uniform_error
end
end MultiplicationBudget.BUniform
