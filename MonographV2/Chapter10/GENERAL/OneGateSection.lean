import OneGate
open Set Filter Topology Polynomial SignBudget
open SignBudget.Pencil SignBudget.Pencil.Compiler
namespace MF01.General.LowGate
noncomputable section
set_option maxRecDepth 4096

def oneR (z : RawWeights 1) (p : Coeff (2^1)) : ℝ :=
  p 2 / ((show Fin 9 → ℝ from z) 1 * (show Fin 9 → ℝ from z) 4)
def oneB0 (z : RawWeights 1) (p : Coeff (2^1)) : ℝ :=
  p 0 - oneR z p * ((show Fin 9 → ℝ from z) 0 * (show Fin 9 → ℝ from z) 3)
def oneB1 (z : RawWeights 1) (p : Coeff (2^1)) : ℝ :=
  p 1 - oneR z p * ((show Fin 9 → ℝ from z) 0 * (show Fin 9 → ℝ from z) 4 +
    (show Fin 9 → ℝ from z) 1 * (show Fin 9 → ℝ from z) 3)

/-- First gate and every padded slot left unchanged; exactly the three
actual readout slots are solved. -/
def oneLift (z : RawWeights 1) (p : Coeff (2^1)) : RawWeights 1 :=
  fun i : Fin 9 => if i = 6 then oneB0 z p else if i = 7 then oneB1 z p else
    if i = 8 then oneR z p else z i

lemma full_one_nonzero (z : RawWeights 1) (hz : z∈fullDegree 1) :
    (show Fin 9 → ℝ from z) 1 * (show Fin 9 → ℝ from z) 4 ≠ 0 := by
  have h : rawMap 1 z 2 ≠ 0 := hz
  rw [oneGate_coeff2] at h
  exact (mul_ne_zero_iff.mp h).2

theorem oneLift_right_inverse (z : RawWeights 1) (hz : z∈fullDegree 1)
    (p : Coeff (2^1)) : rawMap 1 (oneLift z p) = p := by
  have h := full_one_nonzero z hz
  funext i
  fin_cases i
  · change rawMap 1 (oneLift z p) 0 = p 0
    rw [oneGate_coeff0]
    change oneB0 z p + oneR z p * ((show Fin 9 → ℝ from z) 0*(show Fin 9 → ℝ from z) 3)=p 0
    unfold oneB0; ring
  · change rawMap 1 (oneLift z p) 1 = p 1
    rw [oneGate_coeff1]
    change oneB1 z p + oneR z p * ((show Fin 9 → ℝ from z) 0*(show Fin 9 → ℝ from z) 4+(show Fin 9 → ℝ from z) 1*(show Fin 9 → ℝ from z) 3)=p 1
    unfold oneB1; ring
  · change rawMap 1 (oneLift z p) 2 = p 2
    rw [oneGate_coeff2]
    change oneR z p * ((show Fin 9 → ℝ from z) 1*(show Fin 9 → ℝ from z) 4)=p 2
    unfold oneR; exact div_mul_cancel₀ _ h

theorem oneLift_through (z : RawWeights 1) (hz : z∈fullDegree 1) :
    oneLift z (rawMap 1 z) = z := by
  have h := full_one_nonzero z hz
  have he : oneR z (rawMap 1 z) = (show Fin 9 → ℝ from z) 8 := by
    unfold oneR
    rw [oneGate_coeff2]
    exact mul_div_cancel_right₀ _ h
  have h0 : oneB0 z (rawMap 1 z) = (show Fin 9 → ℝ from z) 6 := by
    unfold oneB0
    rw [oneGate_coeff0,he]
    ring
  have h1 : oneB1 z (rawMap 1 z) = (show Fin 9 → ℝ from z) 7 := by
    unfold oneB1
    rw [oneGate_coeff1,he]
    ring
  funext i
  change Fin 9 at i
  change (if i=(6:Fin 9) then oneB0 z (rawMap 1 z) else if i=7 then oneB1 z (rawMap 1 z) else
    if i=8 then oneR z (rawMap 1 z) else z i)=z i
  split_ifs with hi hi hi
  · rw [hi]; exact h0
  · rw [hi]; exact h1
  · rw [hi]; exact he
  · rfl

theorem oneLift_continuous (z : RawWeights 1) : Continuous (oneLift z) := by
  apply continuous_pi
  intro i
  change Fin 9 at i
  change Continuous (fun p => if i=(6:Fin 9) then oneB0 z p else if i=7 then oneB1 z p else
    if i=8 then oneR z p else z i)
  split_ifs
  · unfold oneB0 oneR; fun_prop
  · unfold oneB1 oneR; fun_prop
  · unfold oneR; fun_prop
  · exact continuous_const

theorem oneFullDegree_robust : fullDegree 1 ⊆ robustLocus (rawMap 1) := by
  apply subset_interior_iff.mpr
  refine ⟨fullDegree 1, fullDegree_open 1, Subset.rfl, ?_⟩
  intro z hz U hU
  have hcont := (oneLift_continuous z).continuousAt (x := rawMap 1 z)
  have hu : oneLift z ⁻¹' U ∈ 𝓝 (rawMap 1 z) :=
    hcont (by rw [oneLift_through z hz]; exact hU)
  refine ⟨oneLift z ⁻¹' U,hu,?_⟩
  rintro p ⟨hpU,_⟩
  exact ⟨oneLift z p,hpU,oneLift_right_inverse z hz p⟩
end
end MF01.General.LowGate
