module

public import OrderedB.Regular
public import MatrixCertificates.MultiplicationChartDiscard

/-! Real openness of the ordered map on the centered slice. A nonempty open set of real outputs has no inverse on either deleted row. -/
@[expose] public section
namespace MultiplicationBudget.OrderedB
open Filter Topology Polynomial Chart
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 2000000

abbrev Center := Fin 31 → ℝ

def allCentered : Set Center := {y | ∃ (z : Rest ℝ) (u v : ℝ), values (Y z u v) = y}

def pad (x : Center) : R33 := fun i =>
  if h : i.val < 31 then x ⟨i.val,h⟩ else if i = 32 then 1 else 0

theorem continuous_pad : Continuous pad := by
  apply continuous_pi
  intro i
  unfold pad
  by_cases h : i.val < 31
  · simp only [dite_eq_left h]
    exact continuous_apply _
  · simp only [dite_eq_right h]
    exact continuous_const

def unpack {R : Type*} (w : Slots R) : Rest R := fun i =>
  if h : i.val < 8 then w ⟨i.val+1,by omega⟩ else w ⟨i.val+3,by omega⟩

theorem reconstruct {R : Type*} [Zero R] [One R] (w : Slots R)
    (hg : w 0 = 0) (hl : w 32 = 1) :
    assemble (unpack w) (w 10) (w 9) = w := by
  funext i
  fin_cases i <;> first | rfl | exact hg.symm | exact hl.symm

theorem centered_preimage {w : Slots ℝ} {x : Center} (he : vec (raw w) = pad x) :
    values (Y (unpack w) (w 10) (w 9)) = x := by
  have h₁ : (raw w).coeff 32 = 1 := congrFun he 32
  have h₂ : (raw w).coeff 31 = 0 := congrFun he 31
  have hl := (raw_top w).1.symm.trans h₁
  rw [(raw_top w).2,hl,one_mul] at h₂
  have hg : w 0 = 0 := (mul_eq_zero.mp h₂).resolve_left (by norm_num)
  rw [← centered_raw,reconstruct w hg hl]
  funext i
  exact (congrFun he ⟨i.val,by omega⟩).trans (dite_eq_left i.isLt)

def target (b : Bool) : Center := values (raw (weights b 0))

theorem pad_target (b : Bool) : pad (target b) = outputs b 0 := by
  have h₀ : weights b 0 0 = 0 := by cases b <;> norm_num [weights,point]
  have h₃₂ : weights b 0 32 = 1 := by cases b <;> norm_num [weights,point]
  funext i
  by_cases h : i.val < 31
  · rw [pad,dite_eq_left h]
    rfl
  have : i=31 ∨ i=32 := by omega
  rcases this with rfl | rfl
  · change (0:ℝ) = (raw (weights b 0)).coeff 31
    rw [(raw_top _).2,h₀,mul_zero,mul_zero]
  · change (1:ℝ) = (raw (weights b 0)).coeff 32
    rw [(raw_top _).1,h₃₂]

theorem real_neighborhood (b : Bool) : allCentered ∈ 𝓝 (target b) := by
  have h : pad ⁻¹' Set.range (outputs b) ∈ 𝓝 (target b) := by
    apply continuous_pad.continuousAt.preimage_mem_nhds
    rw [pad_target]
    exact (certificate b).2.2
  apply Filter.mem_of_superset h
  rintro x ⟨v,hv⟩
  exact ⟨_,_,_,centered_preimage (w := weights b v) hv⟩

def missesBoth : Set Center :=
  {y | ∀ (z : Rest ℝ) (u v : ℝ), values (Y z u v) = y →
    e2 z u v ≠ 0 ∧ e1 z u v ≠ 0}

theorem on_open_targets :
    ∃ s : Set Center, IsOpen s ∧ Dense s ∧ s ⊆ missesBoth := by
  obtain ⟨q,hq,h⟩ := generic_exclusion.{0}
  let p := MvPolynomial.map (algebraMap ℚ ℝ) q
  have hp : p ≠ 0 := (map_ne_zero_iff _ (MvPolynomial.map_injective
    (algebraMap ℚ ℝ) (algebraMap ℚ ℝ).injective)).mpr hq
  refine ⟨{x | MvPolynomial.eval x p ≠ 0},
    isOpen_ne_fun (MvPolynomial.continuous_eval p) continuous_const,?_,?_⟩
  · rw [dense_iff_inter_open]
    intro U hU hn
    by_contra he
    apply hp
    exact Dimension.zero_of_vanish_on_open p hU hn fun x hx =>
      Classical.byContradiction fun hv => he ⟨x,hx,hv⟩
  · rintro x hx z u v rfl
    apply h z u v
    change MvPolynomial.eval _ p ≠ 0 at hx
    simpa only [p,MvPolynomial.eval_map,MvPolynomial.aeval_def] using hx

theorem missed_open_image (b : Bool) :
    ∀ U ∈ 𝓝 (target b), ∃ V : Set Center, V.Nonempty ∧ IsOpen V ∧
    V ⊆ U ∩ allCentered ∩ missesBoth := by
  intro U hu
  obtain ⟨s,ho,hd,hs⟩ := on_open_targets
  obtain ⟨T,ht,op,hx⟩ := mem_nhds_iff.mp (inter_mem hu (real_neighborhood b))
  exact ⟨T ∩ s, dense_iff_inter_open.mp hd T op ⟨_,hx⟩,op.inter ho,Set.inter_subset_inter ht hs⟩

end
end MultiplicationBudget.OrderedB
