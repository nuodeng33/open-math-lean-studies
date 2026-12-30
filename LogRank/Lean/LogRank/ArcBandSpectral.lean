module

public import LogRank.SobolevChange
public import LogRank.PairBandSpectrum

/-! A common spectral resolution for all sharp singular-value cutoffs. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Finset Matrix Jet Compression PairBand BinaryGrowth
open scoped Classical

namespace Sharp

variable {I J : Type} [Fintype I] [Fintype J] {K : Matrix I J ℝ} {s t : ℝ}

def axis (K : Matrix I J ℝ) : StatePick.View (K * Kᵀ) :=
  StatePick.see (by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose K)

def keep (K : Matrix I J ℝ) (t : ℝ) := univ.filter fun i => t ≤ (axis K).d i

def cut (K : Matrix I J ℝ) (t : ℝ) := Spectrum.blockOf (axis K) (keep K t)

theorem ortho (K : Matrix I J ℝ) (t : ℝ) : Ortho (cut K t) := Spectrum.proj _ _

theorem nested (K : Matrix I J ℝ) (h : s ≤ t) : cut K s * cut K t = cut K t := by
  rw [cut,cut,Spectrum.blockOf,Spectrum.blockOf,Angle.build_prod (axis K).right]
  congr 1
  funext i
  by_cases hi : i ∈ keep K t
  · have hj : i ∈ keep K s := mem_filter.mpr ⟨mem_univ _,h.trans (mem_filter.mp hi).2⟩
    simp [PairLaw.ind,hj,hi]
  simp [PairLaw.ind,hi]

theorem of_limit (h : limit (Kᵀ*K) t) : Cost K t := by
  intro x
  change Moment.test K x ≤ _
  rw [Moment.test_cov]
  exact h x

theorem residual (K : Matrix I J ℝ) (ht : 0 < t) : Cost (K - cut K t * K) t := by
  have he : 1 - cut K t = Spectrum.blockOf (axis K) (keep K t)ᶜ := by
    have hv := Spectrum.scalar (axis K) 1
    rw [one_smul] at hv
    rw [← hv,cut,Spectrum.blockOf,rebuild_sub]
    unfold Spectrum.blockOf
    congr 1
    funext i
    by_cases hi : i ∈ keep K t <;> simp [PairLaw.ind,hi]
  suffices hh : Cost ((1 - cut K t) * K)ᵀ t by
    simpa only [transpose_transpose,Matrix.sub_mul,Matrix.one_mul] using hh.transp ht.le
  apply of_limit
  rw [transpose_transpose,transpose_mul,(ortho K t).rest.symm,
    Matrix.mul_assoc,← Matrix.mul_assoc K,← Matrix.mul_assoc,he]
  exact Spectrum.low _ _ ht.le fun i hi => (lt_of_not_ge fun h =>
    (mem_compl.mp hi) (mem_filter.mpr ⟨mem_univ _,h⟩)).le

theorem inverse (K : Matrix I J ℝ) (ht : 0 < t) :
    ∃ C, K * C = cut K t ∧ Cost C t⁻¹ := by
  let V := axis K
  let d : I → ℝ := fun i => if i ∈ keep K t then (V.d i)⁻¹ else 0
  have hd (i : I) (hi : i ∈ keep K t) : 0 < V.d i := ht.trans_le (mem_filter.mp hi).2
  have he : (fun i => V.d i * d i) = PairLaw.ind (keep K t) := by
    funext i
    by_cases hi : i ∈ keep K t
    · simp [PairLaw.ind,d,hi,(hd _ hi).ne']
    simp [PairLaw.ind,d,hi]
  refine ⟨Kᵀ * rebuild V.O d,?_,of_limit ?_⟩
  · rw [← Matrix.mul_assoc]
    conv => lhs; lhs; rw [V.eq]
    rw [Angle.build_prod V.right,he]
    rfl
  rw [transpose_mul,transpose_transpose,Spectrum.symmetric,← Matrix.mul_assoc,
    Matrix.mul_assoc _ K, PairBand.Spectrum.sandwich V]
  apply PairBand.Spectrum.cap V
  intro i
  by_cases hi : i ∈ keep K t
  · have hi' : (V.d i)⁻¹ ≤ t⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le ht (mem_filter.mp hi).2
    simpa only [d,hi,ite_true,inv_mul_cancel₀ (hd _ hi).ne',one_mul] using hi'
  simpa only [d,hi,ite_false,zero_mul] using (inv_pos.mpr ht).le

end Sharp
end LogRank.Square.Fast.Arc
