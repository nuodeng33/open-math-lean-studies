module

public import Ch4.TrueCharts

@[expose] public section

/-! Chapter 4 §4.2. Homogeneity and pointwise estimates use the Euclidean
metric on all 33 coefficients. The input translation is never treated as an
isometry. -/
namespace MultiplicationBudget.JointDensity
open Set Metric BCScalar Topology
noncomputable section

def Stable (S : Set Coefficients) : Prop :=
  ∀ (a : ℝ), a ≠ 0 → ∀ x ∈ S, a • x ∈ S

theorem stable_A : Stable AScalar.outputs := by
  rintro a ha _ ⟨p,hp,rfl⟩
  refine ⟨a • p,?_,(AScalar.coeffs_smul _ _ _).symm⟩
  simpa only [AScalar.act,Polynomial.taylor_zero] using hp.affine ha 0

theorem stable_BC (s : Kind) : Stable (outputs s) := by
  rintro a ha _ ⟨p,hp,rfl⟩
  refine ⟨a • p,?_,(AScalar.coeffs_smul 32 _ _).symm⟩
  simpa only [BCScalar.act,Polynomial.taylor_zero] using hp.affine ha 0

theorem Stable.union {S T : Set Coefficients} (h : Stable S) (k : Stable T) :
    Stable (S ∪ T) := by
  rintro a ha x (hx | hx)
  · exact Or.inl (h a ha x hx)
  · exact Or.inr (k a ha x hx)

theorem stable_charts : Stable charts := (stable_A.union (stable_BC .B)).union (stable_BC .C)

theorem charts_nonempty : charts.Nonempty :=
  (AScalar.actual_nonempty.mono subset_union_left).mono subset_union_left

theorem Stable.zero {S : Set Coefficients} (h : Stable S) (hs : S.Nonempty) :
    (0 : Coefficients) ∈ closure S := by
  obtain ⟨x,hx⟩ := hs
  have hc : Continuous (fun a : ℝ => a • x) := continuous_id.smul continuous_const
  have h0 : (0 : ℝ) ∈ closure ({0}ᶜ : Set ℝ) := by rw [closure_compl_singleton]; trivial
  have hm : (fun a : ℝ => a • x) '' ({0}ᶜ : Set ℝ) ⊆ S := by
    rintro _ ⟨a,ha,rfl⟩
    exact h a ha x hx
  simpa only [zero_smul] using closure_mono hm (mem_closure_image hc.continuousAt h0)

theorem Stable.all_scalars {S : Set Coefficients} (h : Stable S) (hs : S.Nonempty)
    (a : ℝ) {x : Coefficients} (hx : x ∈ closure S) : a • x ∈ closure S := by
  by_cases ha : a = 0
  · rw [ha,zero_smul]
    exact h.zero hs
  have hc : Continuous (fun y : Coefficients => a • y) :=
    by fun_prop
  have hm : (fun y : Coefficients => a • y) '' S ⊆ S := by
    rintro _ ⟨y,hy,rfl⟩
    exact h a ha y hy
  exact closure_mono hm (mem_closure_image hc.continuousAt hx)

theorem Stable.distance_le {S : Set Coefficients} (h : Stable S) (hs : S.Nonempty)
    (a : ℝ) (x : Coefficients) :
    infDist (a • x) (closure S) ≤ |a| * infDist x (closure S) := by
  obtain ⟨y,hy,he⟩ := isClosed_closure.exists_infDist_eq_dist hs.closure x
  rw [he]
  refine (infDist_le_dist_of_mem (h.all_scalars hs a hy)).trans_eq ?_
  rw [dist_eq_norm,dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs]

theorem Stable.distance {S : Set Coefficients} (h : Stable S) (hs : S.Nonempty)
    (a : ℝ) (x : Coefficients) :
    infDist (a • x) (closure S) = |a| * infDist x (closure S) := by
  refine le_antisymm (h.distance_le hs a x) ?_
  by_cases ha : a = 0
  · rw [ha,abs_zero,zero_mul]
    exact infDist_nonneg
  have hi := h.distance_le hs a⁻¹ (a • x)
  rw [inv_smul_smul₀ ha,abs_inv] at hi
  exact (le_inv_mul_iff₀ (abs_pos.mpr ha)).mp hi

theorem lipschitz (S : Set Coefficients) : LipschitzWith 1 (fun y => infDist y (closure S)) :=
  lipschitz_infDist_pt _

theorem dominant_homogeneous (a : ℝ) (x : Coefficients) :
    infDist (a • x) (closure exactOutputs) = |a| * infDist x (closure exactOutputs) := by
  rw [exact_closure]
  exact stable_charts.distance charts_nonempty a x

def fullOutputs : Set Coefficients := encode '' Upper.coefficientOutputs 32

theorem stable_full : Stable fullOutputs := by
  rintro a ha _ ⟨v,⟨p,n,hn,hp,hd,hv⟩,rfl⟩
  refine ⟨a • v,⟨a • p,n,hn,hp.scaleOutput a,?_,?_⟩,map_smul encode a v⟩
  · rw [Polynomial.natDegree_smul _ ha,hd]
  · intro i
    change a * v i = _
    rw [hv]
    rfl

theorem exact_subset_full : exactOutputs ⊆ fullOutputs :=
  Set.image_mono Classify32.dominant_subset

theorem full_nonempty_set : fullOutputs.Nonempty :=
  (charts_nonempty.mono charts_subset_exact).mono exact_subset_full

#print axioms Stable
#print axioms stable_A
#print axioms stable_BC
#print axioms Stable.union
#print axioms stable_charts
#print axioms charts_nonempty
#print axioms Stable.zero
#print axioms Stable.all_scalars
#print axioms Stable.distance_le
#print axioms Stable.distance
#print axioms lipschitz
#print axioms dominant_homogeneous
#print axioms fullOutputs
#print axioms stable_full
#print axioms exact_subset_full
#print axioms full_nonempty_set
end
end MultiplicationBudget.JointDensity
