import Batteries.Tactic.OpenPrivate
import O5ReluFirstPhysicalMode

/-! Geometry of the anchored directional potential for the actual
hybrid gate fan. All tests at a zero anchor are weak half-space tests,
and an already resolved gate is never constrained by its residual sign. -/
open Filter Set Finset InnerProductSpace
open scoped Topology
open MAIS.Decay MAIS.SelectionRadial MAIS.SelectionFace MAIS.SelectionFaceOperator
open MAIS.SelectionUniformFace MAIS.SelectionFaceTaylor MAIS.SelectionTaylorRemainder
open MAIS.SelectionEnergy MAIS.O5Exponential
open private MAIS.SelectionFaceOperator.face_tensor from MAISSelectionFaceOperator
open private MAIS.O5ExponentialAngular.physicalFaceGenerator_inner from O5ReluPhysicalFanPotential
namespace MAIS.O5ExponentialAngular
noncomputable section
variable {I G : Type} [Group G] [Fintype G] [Fintype I]

def HybridClosed (s : GateStatus I G) (b : GateMask I G) (p : Params I G) : Prop :=
  ∀ i j k, match s i j k with
    | some sign => b i j k = sign
    | none => if b i j k then 0 ≤ gate p i j k else gate p i j k ≤ 0

theorem hybridClosed_at_residualMask (s : GateStatus I G) (p : Params I G) :
    HybridClosed s (residualMask s p) p := by
  intro i j k
  cases h : s i j k with
  | some sign => simp [h,residualMask]
  | none =>
    simpa [h,residualMask, gate] using (closedAt_maskAt p i j k)

theorem isClosed_hybridDomain (s : GateStatus I G) (b : GateMask I G) :
    IsClosed {p : Params I G | HybridClosed s b p} := by
  have hg (i : I) (j k : G) : Continuous (fun p : Params I G => gate p i j k) := by
    unfold gate
    fun_prop
  let V (i : I) (j k : G) := {p : Params I G |
    match s i j k with
      | some sign => b i j k = sign
      | none => if b i j k then 0 ≤ gate p i j k else gate p i j k ≤ 0}
  have hv (i : I) (j k : G) : IsClosed (V i j k) := by
    unfold V
    cases hs : s i j k with
    | some sign =>
      simp only [hs]
      by_cases he : b i j k = sign <;> simp [he]
    | none =>
      simp only [hs]
      cases hb : b i j k
      · simpa only [hb,Bool.false_eq_true,if_false] using isClosed_le (hg i j k) continuous_const
      · simpa only [hb,if_true] using isClosed_le continuous_const (hg i j k)
  have hS : {p : Params I G | HybridClosed s b p} = ⋂ i, ⋂ j, ⋂ k, V i j k := by
    ext p
    simp only [HybridClosed,Set.mem_setOf_eq,Set.mem_iInter,V]
  rw [hS]
  exact isClosed_iInter (fun i => isClosed_iInter (fun j => isClosed_iInter (hv i j)))

def directionalStatus (s : GateStatus I G) (w : Params I G) : GateStatus I G :=
  fun i a b => match s i a b with
    | some sign => some sign
    | none => if gate w i a b = 0 then none else some (decide (0 ≤ gate w i a b))

omit [Group G] [Fintype G] [Fintype I] in
private theorem gate_sub_exact (p q : Params I G) (i : I) (a b : G) :
    gate (p-q) i a b = gate p i a b-gate q i a b := by
  simp [gate]
  ring

theorem directional_closed_points (s : GateStatus I G) (b : GateMask I G) (w z : Params I G)
    (hw : HybridClosed s b w) (hz : HybridClosed s b z) :
    HybridClosed (directionalStatus s w) b w ∧
      HybridClosed (directionalStatus s w) b z ∧ HybridClosed (directionalStatus s w) b (z-w) := by
  have hh (i : I) (a k : G) :
    let rule := fun p : Params I G =>
      match directionalStatus s w i a k with
        | some sign => b i a k = sign
        | none => if b i a k then 0 ≤ gate p i a k else gate p i a k ≤ 0
    rule w ∧ rule z ∧ rule (z-w) := by
    dsimp only
    have h₁ := hw i a k
    have h₂ := hz i a k
    cases hs : s i a k with
    | some sign => simpa [directionalStatus,hs] using And.intro h₁ (And.intro h₁ h₁)
    | none =>
      by_cases h0 : gate w i a k = 0
      · simpa [directionalStatus,hs,h0,gate_sub_exact] using And.intro h₁ (And.intro h₂ h₂)
      · have hB : b i a k = decide (0 ≤ gate w i a k) := by
          cases hb : b i a k
          · have hn : gate w i a k < 0 := lt_of_le_of_ne (by simpa [hs,hb] using h₁) h0
            simp [not_le.mpr hn]
          · have hp : 0 ≤ gate w i a k := by simpa [hs,hb] using h₁
            simp [hp]
        simp [directionalStatus,hs,h0,hB]
  exact ⟨fun i a k => (hh i a k).1,fun i a k => (hh i a k).2.1,fun i a k => (hh i a k).2.2⟩

private theorem hybridLogits_eq_frozen_of_closed (s : GateStatus I G) (b : GateMask I G) (p : Params I G)
    (h : HybridClosed s b p) : hybridLogits s p = frozenLogits b p := by
  funext a k c
  unfold hybridLogits frozenLogits
  apply sum_congr rfl
  intro i _
  have hB := h i a k
  change hybridGate s p i a k * p.2.2 i c = (if b i a k then gate p i a k else 0)*p.2.2 i c
  cases hs : s i a k with
  | some sign =>
    have hb : b i a k = sign := by simpa [hs] using hB
    cases sign <;> simp [hybridGate,hs,hb]
  | none =>
    cases hb : b i a k
    · have hn : gate p i a k ≤ 0 := by simpa [hs,hb] using hB
      simp [hybridGate,hs,hb,max_eq_left hn]
    · have hp : 0 ≤ gate p i a k := by simpa [hs,hb] using hB
      simp [hybridGate,hs,hb,max_eq_right hp]

def PhysicalClosedFace (s : GateStatus I G) (f : FaceIndex I G) : Set (ParameterSpace I G) :=
  {x | HybridClosed s f.1 (parameterTables x) ∧ x ∈ maskPlane f.2}

theorem physicalClosedFace_isClosed (s : GateStatus I G) (f : FaceIndex I G) :
    IsClosed (PhysicalClosedFace s f) :=
  ((isClosed_hybridDomain s f.1).preimage parameterTables.continuous).inter
    (Submodule.closed_of_finiteDimensional (maskPlane f.2))

theorem actual_mem_physicalClosedFace (s : GateStatus I G) (p : Params I G) :
    packParameters p ∈ PhysicalClosedFace s (residualMask s p,residualTied s p) := by
  constructor
  · rw [parameterTables_pack]
    exact hybridClosed_at_residualMask s p
  · intro i a b h
    change gate (parameterTables (packParameters p)) i a b = 0
    rw [parameterTables_pack]
    exact (of_decide_eq_true h).2

theorem hybridPotential_as_halfRay_on_face (rate : ℝ) (s : GateStatus I G) (f : FaceIndex I G)
    {x : ParameterSpace I G} (hx : x ∈ PhysicalClosedFace s f) :
    hybridPotential rate s x = ray (physicalAmbientGenerator rate f) x/2 := by
  let w : maskPlane f.2 := ⟨x,hx.2⟩
  have hj : maskInclusion f.2 w = parameterTables x := rfl
  have hf : quadratic (faceBilinear f.1 (maskInclusion f.2)) w =
      centeredHybrid s (parameterTables x) := by
    rw [MAIS.SelectionFaceOperator.face_tensor,hj,centeredHybrid,
      hybridLogits_eq_frozen_of_closed _ _ _ hx.1]
    rfl
  change hybridPotential rate s (w : ParameterSpace I G) =
      ray (ambientFaceOperator (maskPlane f.2) (physicalFaceGenerator rate f.1 f.2)) w/2
  rw [ambientFaceOperator_ray_subtype,ray,MAIS.O5ExponentialAngular.physicalFaceGenerator_inner,real_inner_self_eq_norm_sq]
  rw [faceOperator,operator_quadratic,hf,hybridPotential]
  change _ = (2*(_-rate*‖x‖^2))/2
  ring

/-- The directional re-freezing is a continuous expression in the
increment. On each common late face it is the exact linear first
variation minus the extracted exponent's radial term. -/
def anchoredPotential (rate nu : ℝ) (s : GateStatus I G) (w v : ParameterSpace I G) : ℝ :=
  let ss := directionalStatus s (parameterTables w)
  hybridPotential rate ss (w+v)-hybridPotential rate ss w-hybridPotential rate ss v-
    nu*inner ℝ w v

theorem anchoredPotential_continuous (rate nu : ℝ) (s : GateStatus I G)
    (w : ParameterSpace I G) : Continuous (anchoredPotential rate nu s w) := by
  unfold anchoredPotential
  have h := hybridPotential_continuous rate (directionalStatus s (parameterTables w))
  exact (((h.comp (continuous_const.add continuous_id)).sub continuous_const).sub h).sub
    (continuous_const.mul (innerSL ℝ w).continuous)

private theorem symmetric_ray_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : E →L[ℝ] E) (hA : A.toLinearMap.IsSymmetric) (x y : E) :
    ray A (x+y)/2-ray A x/2-ray A y/2 = inner ℝ (A x) y := by
  have he : inner ℝ (A y) x = inner ℝ (A x) y :=
    (hA y x).trans (real_inner_comm _ _)
  simp only [ray,map_add,inner_add_left,inner_add_right,he]
  ring

theorem anchoredPotential_linear_on_common_face (rate nu : ℝ) (s : GateStatus I G)
    (f : FaceIndex I G) (w z : ParameterSpace I G)
    (hw : w ∈ PhysicalClosedFace s f) (hz : z ∈ PhysicalClosedFace s f) :
    anchoredPotential rate nu s w (z-w) =
      inner ℝ (physicalAmbientGenerator rate f w - nu • w) (z-w) := by
  let ss := directionalStatus s (parameterTables w)
  obtain ⟨hW,hZ,hV⟩ := directional_closed_points s f.1 (parameterTables w) (parameterTables z) hw.1 hz.1
  have hw' : w ∈ PhysicalClosedFace ss f := ⟨hW,hw.2⟩
  have hz' : z ∈ PhysicalClosedFace ss f := ⟨hZ,hz.2⟩
  have hv' : z-w ∈ PhysicalClosedFace ss f := ⟨by simpa only [map_sub] using hV,
    (maskPlane f.2).sub_mem hz.2 hw.2⟩
  have hzw : w+(z-w) = z := by abel
  unfold anchoredPotential
  dsimp only
  rw [hzw,hybridPotential_as_halfRay_on_face rate ss f hz',
    hybridPotential_as_halfRay_on_face rate ss f hw',
    hybridPotential_as_halfRay_on_face rate ss f hv']
  have he := symmetric_ray_add _ (physicalAmbientGenerator_symmetric rate f) w (z-w)
  rw [hzw] at he
  rw [he,inner_sub_left,real_inner_smul_left]

#print axioms physicalClosedFace_isClosed
#print axioms anchoredPotential_linear_on_common_face
end
end MAIS.O5ExponentialAngular
