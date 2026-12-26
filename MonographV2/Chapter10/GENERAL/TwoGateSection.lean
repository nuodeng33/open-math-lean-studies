import LowGateAlgebra
open Set Filter Topology Polynomial SignBudget
open SignBudget.Pencil SignBudget.Pencil.Compiler
namespace MF01.General.LowGate
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

def new19 (z : RawWeights 2) (p : Coeff (2^2)) : ℝ := p 4 / (l2 z * r2 z)
def newL1 (z : RawWeights 2) (p : Coeff (2^2)) : ℝ :=
  (p 3 / new19 z p - l2 z * r1 z) / r2 z
def new9 (z : RawWeights 2) (p : Coeff (2^2)) : ℝ :=
  newL1 z p - (show Fin 20 → ℝ from z) 10 * q1 z
def new18 (z : RawWeights 2) (p : Coeff (2^2)) : ℝ :=
  (p 2 - new19 z p * (l0 z * r2 z + newL1 z p * r1 z + l2 z * r0 z)) / q2 z
def new17 (z : RawWeights 2) (p : Coeff (2^2)) : ℝ :=
  p 1 - new18 z p * q1 z - new19 z p * (l0 z * r1 z + newL1 z p * r0 z)
def new16 (z : RawWeights 2) (p : Coeff (2^2)) : ℝ :=
  p 0 - new18 z p * q0 z - new19 z p * (l0 z * r0 z)

/-- The original first gate, both leading second-gate register coefficients,
all operand constants and all padded slots remain fixed. Only one linear
entry of the left second-gate operand and the actual final readout slots
are changed. -/
def twoLift (z : RawWeights 2) (p : Coeff (2^2)) : RawWeights 2 :=
  fun i : Fin 20 =>
    if i = 9 then new9 z p else
    if i = 16 then new16 z p else
    if i = 17 then new17 z p else
    if i = 18 then new18 z p else
    if i = 19 then new19 z p else z i

theorem full_two_nonzero (z : RawWeights 2) (hz : z∈fullDegree 2) :
    q2 z ≠ 0 ∧ l2 z ≠ 0 ∧ r2 z ≠ 0 ∧ (show Fin 20 → ℝ from z) 19 ≠ 0 := by
  have htop := (rawMap2_coeff z).2.2.2.2
  have hh : rawMap 2 z 4 ≠ 0 := hz
  rw [htop,out4] at hh
  have h := mul_ne_zero_iff.mp hh
  have h' := mul_ne_zero_iff.mp h.1
  have hq := mul_ne_zero_iff.mp (show (show Fin 20 → ℝ from z) 10 * q2 z ≠ 0 from h'.2)
  exact ⟨hq.2,h'.2,h.2,h'.1⟩

lemma twoLift_data (z : RawWeights 2) (p : Coeff (2^2)) :
    q0 (twoLift z p) = q0 z ∧
    q1 (twoLift z p) = q1 z ∧
    q2 (twoLift z p) = q2 z ∧
    l0 (twoLift z p) = l0 z ∧
    l1 (twoLift z p) = newL1 z p ∧
    l2 (twoLift z p) = l2 z ∧
    r0 (twoLift z p) = r0 z ∧
    r1 (twoLift z p) = r1 z ∧
    r2 (twoLift z p) = r2 z := by
  simp [q0,q1,q2,l0,l1,l2,r0,r1,r2,twoLift,new9]

theorem twoLift_right_inverse (z : RawWeights 2) (hz : z∈fullDegree 2)
    (p : Coeff (2^2)) (hp : p 4 ≠ 0) : rawMap 2 (twoLift z p) = p := by
  obtain ⟨hq,hl,hr,_⟩ := full_two_nonzero z hz
  have hs : new19 z p ≠ 0 := div_ne_zero hp (mul_ne_zero hl hr)
  obtain ⟨hq0,hq1,hq2,hl0,hl1,hl2,hr0,hr1,hr2⟩ := twoLift_data z p
  obtain ⟨h0,h1,h2,h3,h4⟩ := rawMap2_coeff (twoLift z p)
  rw [out0,hq0,hl0,hr0] at h0
  rw [out1,hq1,hl0,hl1,hr0,hr1] at h1
  rw [out2,hq2,hl0,hl1,hl2,hr0,hr1,hr2] at h2
  rw [out3,hl1,hl2,hr1,hr2] at h3
  rw [out4,hl2,hr2] at h4
  simp only [twoLift] at h0 h1 h2 h3 h4
  norm_num at h0 h1 h2 h3 h4
  funext i
  fin_cases i
  · change rawMap 2 (twoLift z p) 0 = p 0
    exact h0.trans (by unfold new16; ring)
  · change rawMap 2 (twoLift z p) 1 = p 1
    exact h1.trans (by unfold new17; ring)
  · change rawMap 2 (twoLift z p) 2 = p 2
    exact h2.trans (by unfold new18; field_simp; ring)
  · change rawMap 2 (twoLift z p) 3 = p 3
    exact h3.trans (by unfold newL1; field_simp; ring)
  · change rawMap 2 (twoLift z p) 4 = p 4
    exact h4.trans (by unfold new19; field_simp)

theorem twoLift_through (z : RawWeights 2) (hz : z∈fullDegree 2) :
    twoLift z (rawMap 2 z) = z := by
  obtain ⟨hq,hl,hr,hz19⟩ := full_two_nonzero z hz
  obtain ⟨h0,h1,h2,h3,h4⟩ := rawMap2_coeff z
  have he19 : new19 z (rawMap 2 z) = (show Fin 20 → ℝ from z) 19 := by
    rw [new19,h4,out4]; field_simp
  have heL1 : newL1 z (rawMap 2 z) = l1 z := by
    rw [newL1,h3,out3,he19]; field_simp; ring
  have he9 : new9 z (rawMap 2 z) = (show Fin 20 → ℝ from z) 9 := by
    rw [new9,heL1,l1]; ring
  have he18 : new18 z (rawMap 2 z) = (show Fin 20 → ℝ from z) 18 := by
    rw [new18,h2,out2,he19,heL1]; field_simp; ring
  have he17 : new17 z (rawMap 2 z) = (show Fin 20 → ℝ from z) 17 := by
    rw [new17,h1,out1,he18,he19,heL1]; ring
  have he16 : new16 z (rawMap 2 z) = (show Fin 20 → ℝ from z) 16 := by
    rw [new16,h0,out0,he18,he19]; ring
  funext i
  change Fin 20 at i
  change (if i = (9 : Fin 20) then new9 z (rawMap 2 z) else
    if i = 16 then new16 z (rawMap 2 z) else if i = 17 then new17 z (rawMap 2 z) else
      if i = 18 then new18 z (rawMap 2 z) else if i = 19 then new19 z (rawMap 2 z) else z i) = z i
  split_ifs with hi hi hi hi hi <;> first | rw [hi] | rfl
  all_goals first | exact he9 | exact he16 | exact he17 | exact he18 | exact he19

/-- The section is continuous at any full-degree coefficient vector, not
merely on the image of the raw map. -/
theorem twoLift_continuousAt (z : RawWeights 2) (hz : z∈fullDegree 2)
    (p : Coeff (2^2)) (hp : p 4 ≠ 0) : ContinuousAt (twoLift z) p := by
  obtain ⟨hq,hl,hr,_⟩ := full_two_nonzero z hz
  have h19 : new19 z p ≠ 0 := div_ne_zero hp (mul_ne_zero hl hr)
  have c19 : ContinuousAt (new19 z) p :=
    (continuous_apply 4).continuousAt.div continuousAt_const (mul_ne_zero hl hr)
  have cL : ContinuousAt (newL1 z) p :=
    (((continuous_apply 3).continuousAt.div c19 h19).sub continuousAt_const).div continuousAt_const hr
  have c9 : ContinuousAt (new9 z) p := cL.sub continuousAt_const
  have c18 : ContinuousAt (new18 z) p := by
    exact (((continuous_apply 2).continuousAt.sub (c19.mul ((continuousAt_const.add (cL.mul continuousAt_const)).add continuousAt_const)))).div continuousAt_const hq
  have c17 : ContinuousAt (new17 z) p := by
    exact (((continuous_apply 1).continuousAt.sub (c18.mul continuousAt_const)).sub (c19.mul (continuousAt_const.add (cL.mul continuousAt_const))))
  have c16 : ContinuousAt (new16 z) p := by
    exact (((continuous_apply 0).continuousAt.sub (c18.mul continuousAt_const)).sub (c19.mul continuousAt_const))
  apply continuousAt_pi.mpr
  intro i
  change Fin 20 at i
  change ContinuousAt (fun p => if i = (9 : Fin 20) then new9 z p else
    if i = 16 then new16 z p else if i = 17 then new17 z p else
      if i = 18 then new18 z p else if i = 19 then new19 z p else z i) p
  split_ifs <;> first | exact c9 | exact c16 | exact c17 | exact c18 | exact c19 | exact continuousAt_const

theorem twoFullDegree_robust : fullDegree 2 ⊆ robustLocus (rawMap 2) := by
  apply subset_interior_iff.mpr
  refine ⟨fullDegree 2, fullDegree_open 2, Subset.rfl, ?_⟩
  intro z hz U hU
  have hp : rawMap 2 z 4 ≠ 0 := hz
  have hcont := twoLift_continuousAt z hz (rawMap 2 z) hp
  have hu : twoLift z ⁻¹' U ∈ 𝓝 (rawMap 2 z) :=
    hcont (by rw [twoLift_through z hz]; exact hU)
  have hs : {p : Coeff (2^2) | p 4 ≠ 0} ∈ 𝓝 (rawMap 2 z) :=
    (isOpen_ne.preimage (continuous_apply 4)).mem_nhds hp
  refine ⟨(twoLift z ⁻¹' U) ∩ {p | p 4 ≠ 0}, inter_mem hu hs, ?_⟩
  rintro p ⟨⟨hpU,hp4⟩,_⟩
  exact ⟨twoLift z p,hpU,twoLift_right_inverse z hz p hp4⟩

end
end MF01.General.LowGate
