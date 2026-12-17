module

public import O5ReluResonantSlopeTransfer
public import O5ReluResonantProjectedQuartic

@[expose] public section

/-! The one compact-level slope is shared across all genuine tied faces.
The big-speed branch never requires a quartic projection; a point in a
small-speed face is treated by physical (9) with uniform constants. -/
open Filter Set MeasureTheory InnerProductSpace Finset
open scoped Topology
open MAIS.Decay MAIS.SelectionRadial MAIS.SelectionFaceOperator MAIS.SelectionEnergy
open MAIS.SelectionNormalizedFlow MAIS.SelectionFaceProjection MAIS.SelectionTaylorRemainder
open MAIS.SelectionAngularVelocity MAIS.O5ExponentialAngular MAIS.O5AnalyticSlope
open MAIS.SelectionUniformFace MAIS.SelectionFaceTaylor MAIS.O5ResonantTaylor
open MAIS.O5ResonantTransfer

namespace MAIS.O5ResonantMultiFace
noncomputable section
variable {I G : Type} [Group G] [Fintype G] [Fintype I]

def faceQuartic (f : FaceIndex I G) : maskPlane f.2 → ℝ :=
  quarticPullback tableLoss (faceBilinear f.1 (maskInclusion f.2))

def faceEigenspace (rate : ℝ) (f : FaceIndex I G) : Submodule ℝ (maskPlane f.2) :=
  eigenspace (faceOperator f.1 (maskInclusion f.2)) rate

theorem common_actual_face_slope (rate l : ℝ) (hKL : SmallFiniteDimensionalAnalyticSlope) :
    ∃ ε α C : ℝ, 0 < ε ∧ 1/2 ≤ α ∧ α < 1 ∧ 0 < C ∧
      ∀ (f : FaceIndex I G) (y : maskPlane f.2), y ∈ faceEigenspace rate f → ‖y‖ = 1 →
        |faceQuartic f y-l| ≤ ε → |faceQuartic f y-l|^α ≤ C*
          ‖(tangentSpace (faceEigenspace rate f) y).starProjection (gradient (faceQuartic f) y)‖ := by
  classical
  have hEach (f : FaceIndex I G) :=
    uniform_normalized_quartic_slope hKL (tableLoss (G := G)) (faceBilinear f.1 (maskInclusion f.2))
      (faceEigenspace rate f) l
  choose ε a c hε ha ha' hc hSlope using hEach
  let E := insert (1:ℝ) (Finset.univ.image ε)
  let A := insert (1/2:ℝ) (Finset.univ.image a)
  let C := insert (1:ℝ) (Finset.univ.image c)
  have hE : E.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  have hA : A.Nonempty := ⟨1/2,Finset.mem_insert_self _ _⟩
  have hC : C.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  let R := E.min' hE
  let α := A.max' hA
  let K := C.max' hC
  have hR : 0 < R := by
    have hm : R ∈ insert (1:ℝ) (Finset.univ.image ε) := E.min'_mem hE
    rw [Finset.mem_insert,Finset.mem_image] at hm
    rcases hm with h|⟨f,_,h⟩
    · rw [h]; exact one_pos
    · rw [← h]; exact hε f
  have hR1 : R ≤ 1 := E.min'_le _ (Finset.mem_insert_self _ _)
  have hα : (1:ℝ)/2 ≤ α := A.le_max' _ (Finset.mem_insert_self _ _)
  have hα' : α < 1 := by
    have hm : α ∈ insert (1/2:ℝ) (Finset.univ.image a) := A.max'_mem hA
    rw [Finset.mem_insert,Finset.mem_image] at hm
    rcases hm with h|⟨f,_,h⟩
    · rw [h]; norm_num
    · rw [← h]; exact ha' f
  have hK : 0 < K := one_pos.trans_le (C.le_max' _ (Finset.mem_insert_self _ _))
  refine ⟨R,α,K,hR,hα,hα',hK,?_⟩
  intro f y hy hy1 hD
  have hR' : R ≤ ε f := E.min'_le _
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem ε (Finset.mem_univ f)))
  have hA' : a f ≤ α := A.le_max' _
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem a (Finset.mem_univ f)))
  have hC' : c f ≤ K := C.le_max' _
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem c (Finset.mem_univ f)))
  let Q := faceEigenspace rate f
  let P := faceQuartic f
  exact (Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) (hD.trans hR1)
    ((by norm_num : 0 ≤ (1:ℝ)/2).trans (ha f)) hA').trans
      ((hSlope f y hy hy1 (hD.trans hR')).trans (mul_le_mul_of_nonneg_right hC' (norm_nonneg _)))

theorem ae_resonant_actual_weighted_power_slope (rate T B l : ℝ)
    (p v : ℝ → Params I G) (hKL : SmallFiniteDimensionalAnalyticSlope) (hB : 0 ≤ B)
    (hpos : ∀ t ≥ T, 0 < normSq (p t)) (hzero : Tendsto p atTop (𝓝 0))
    (hq : Tendsto (fun t => normalizedCorrelation (p t)) atTop (𝓝 rate))
    (hvel : ∀ᵐ t : ℝ, T < t → HasDerivAt p (v t) t)
    (hcl : ∀ᵐ t : ℝ, T < t → -euclideanCovector (v t) ∈ clarke rate (p t))
    (hH : Tendsto (fun t => energyGap rate (p t)/normSq (p t)+B*normSq (p t)) atTop (𝓝 l))
    (hH₀ : ∀ t ≥ T, l ≤ energyGap rate (p t)/normSq (p t)+B*normSq (p t)) :
    ∃ R ≥ T, ∃ α K : ℝ, 1/2 ≤ α ∧ α < 1 ∧ 0 < K ∧
      ∀ᵐ t : ℝ, R < t →
        let s := normSq (p t)
        let D := Real.sqrt (normSq (physicalAngularVelocity (p t) (v t))) / s
        let H := energyGap rate (p t)/s+B*s
        (H-l)^α ≤ K*(D+Real.sqrt s) := by
  obtain ⟨ε,α,K,hε,hα,hα',hK,hS⟩ := common_actual_face_slope (I := I) (G := G) rate l hKL
  obtain ⟨R,hR,C,hC,hP⟩ := ae_actual_resonant_projected_quartic rate T B p v hB hpos hzero hq hvel hcl
  let s t := normSq (p t)
  let H t := energyGap rate (p t)/s t+B*s t
  let D t := Real.sqrt (normSq (physicalAngularVelocity (p t) (v t))) / s t
  have hst : Tendsto s atTop (𝓝 0) := by
    have hC : Continuous (normSq : Params I G → ℝ) := by
      unfold normSq networkSqNorm parameterSqNorm sqNorm
      fun_prop
    simpa [s,normSq,networkSqNorm,parameterSqNorm,sqNorm,Function.comp_def] using (hC.tendsto 0).comp hzero
  have hErr : Tendsto (fun t => C*s t+|H t-l|) atTop (𝓝 0) := by
    simpa using (hst.const_mul C).add ((hH.sub_const l).abs)
  have hHZ : Tendsto (fun t => H t-l) atTop (𝓝 0) := by simpa [H,s] using hH.sub_const l
  obtain ⟨a,ha⟩ := eventually_atTop.mp ((hst.eventually_lt_const zero_lt_one).and
    (hHZ.eventually_lt_const (by norm_num : (0:ℝ)<1)) |>.and
    (hErr.eventually_lt_const hε))
  let K' := 1+K+C^α+K*C
  have hK' : 1 ≤ K' := by
    dsimp only [K']; linarith only [hK,Real.rpow_nonneg hC α,mul_nonneg hK.le hC]
  refine ⟨max R a,hR.trans (le_max_left _ _),α,K',hα,hα',one_pos.trans_le hK',?_⟩
  filter_upwards [hP] with t ht htail
  change (H t-l)^α ≤ K'*(D t+Real.sqrt (s t))
  have htR := (le_max_left R a).trans_lt htail
  have htT := hR.trans_lt htR
  obtain ⟨⟨hs₁,hH₁⟩,hClose⟩ := ha t ((le_max_right R a).trans htail.le)
  have hs := hpos t htT.le
  have hd0 : 0 ≤ D t := div_nonneg (Real.sqrt_nonneg _) hs.le
  have hLow := hH₀ t htT.le
  by_cases hd : D t ≤ 1
  · let f := physicalIndex (p t)
    let P := faceQuartic f
    let Q := faceEigenspace rate f
    obtain ⟨x,_,hy,hy1,_,hEq,hG⟩ := ht htR hd
    let y := normalizedProjection Q x
    change |H t-P y| ≤ C*s t at hEq
    have hN : |P y-l| ≤ ε := by
      have hTri := abs_add_le (P y-H t) (H t-l)
      rw [show P y-H t+(H t-l)=P y-l by ring,abs_sub_comm (P y) (H t)] at hTri
      exact hTri.trans ((add_le_add_left hEq _).trans hClose.le)
    have hQ := hS f y hy hy1 hN
    have hg : |P y-l|^α ≤ K*(D t+C*s t) :=
      hQ.trans (mul_le_mul_of_nonneg_left hG hK.le)
    exact physical_slope_from_quartic_errors hLow hd0 hs.le hs₁.le hC hK.le hα hα'.le hEq hg
  · exact physical_slope_high_speed hLow hH₁.le (le_of_not_ge hd) hK'
      ((by norm_num : (0:ℝ)≤1/2).trans hα)

#print axioms common_actual_face_slope
#print axioms ae_resonant_actual_weighted_power_slope
end
end MAIS.O5ResonantMultiFace
