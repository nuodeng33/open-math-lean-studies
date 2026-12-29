module

public import LogRank.PairBandSpectrum

/-! Compress a positive matrix from both sides. The removed spectral subspace pays for its dimension from the part of the trace it removes. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PairBand

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real Moment JointPick PairLaw BinaryGrowth
variable {a b c p δ ε t α β μ : ℝ}

variable [Fintype Z] {P Q M : Matrix Z Z ℝ} {z : Matrix X Z ℝ}

theorem clip (h : M.PosSemidef) (ha : 0 < a) :
    ∃ P : Matrix Z Z ℝ, Ortho P ∧ a*(P.rank:ℝ) ≤ (P*M).trace ∧
      limit ((1-P)*M*(1-P)) a := by
  let V := StatePick.see h
  let S := univ.filter fun i => a < V.d i
  refine ⟨Spectrum.blockOf V S,Spectrum.proj V S,?_,?_⟩
  · rw [Spectrum.size,Spectrum.part,mul_comm,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun _ hi => (mem_filter.mp hi).2.le
  have he : 1 - Spectrum.blockOf V S = Spectrum.blockOf V Sᶜ := by
    have hv := Spectrum.scalar V 1
    rw [one_smul] at hv
    rw [← hv,Spectrum.blockOf,rebuild_sub]
    unfold Spectrum.blockOf
    congr 1
    funext i
    by_cases hi : i ∈ S <;> simp [ind,hi]
  rw [he]
  exact Spectrum.low _ _ ha.le fun i hi => le_of_not_gt fun h₀ =>
    (mem_compl.mp hi) (mem_filter.mpr ⟨mem_univ _,h₀⟩)

theorem Ortho.energy (h : Ortho P) (S : Finset X) (z : Matrix X Z ℝ) :
    Moment.avg S (fun i => Moment.test P (z i)) = (P * StatePick.avg z S).trace := by
  simp only [h.test,trace_data]

theorem Ortho.expected (h : Ortho P) {S : Finset X}
    (hz : limit (StatePick.avg z S) a) :
    Moment.avg S (fun i => Moment.test P (z i)) ≤ a*P.rank := by
  have hv : Moment.avg S (fun i => Moment.test P (z i)) =
      ∑ j, quad (StatePick.avg z S) (P j) := by
    simp only [ray,← avg_sum]
    simp only [Moment.test,mulVec,dotProduct,pow_two]
  rw [hv,← h.mass,mass_sum,Finset.mul_sum]
  exact sum_le_sum fun i _ => by simpa only [dotProduct,pow_two] using hz (P i)

end LogRank.PairBand
