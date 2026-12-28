module

public import StructureCompetition.PencilSelection.ComplexProduct

/-!
# Only the prescribed complex position survives

ONE-DIRECTION.md §§2–3. Exclude infinity from the same tests and
recover the only finite complex position. Transport the real and
imaginary coordinates through the inverse dilation together.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {P : Prefix} {A G : ℝ[X]} {a b : ℝ} {Y : ℝ[X]} {d : ℝ}

theorem IsolatedPair.complex_unique (h : IsolatedPair P A G) (hc : complexLine P.V A G a b) :
    a = 0 ∧ b = 0 := by
  obtain ⟨_,l,hl⟩ := (reference_along P).observers h.residue
  rw [← reference_v] at hc
  have he := h.separate hl.limit
  have ht := hl.limit.pass (p := A) (by rw [reference_v];exact h.head)
  have hz := he.finite_complex ht (hl.limit.complex hc)
  exact ⟨by simpa using congrArg Complex.re hz,by simpa using congrArg Complex.im hz⟩

theorem IsolatedPair.complex_lower (h : IsolatedPair P A G) :
    ¬complexProduct P.V G 0 := by
  intro hc
  obtain ⟨_,l,hl⟩ := (reference_along P).observers h.residue
  have hp : complexLine (reference P).v G G 0 0 := by
    simpa [complexLine,reference_v] using hc
  have he := (hl.limit.complex hp).1
  simp only [FullTrace.combine,one_mul,Complex.ofReal_zero,mul_zero,add_zero,zero_mul] at he
  apply (h.separate hl.limit).atInfinity
  apply Complex.ofRealHom.injective
  rw [scalar_primary,map_zero]
  exact he

theorem TailData.complex_head (h : TailData Y d)
    (hc : complexLine (chosenPrefix Y d).V (chosenHead Y d) (chosenSecond Y d) a b) :
    a = 0 ∧ b = 0 := by
  have hs := (tailScale_pos h.negative).ne'
  have hr := seed_isolated ⟨_,Metric.ball_subset_closedBall h.box⟩
  have ht := complexProduct.scale hc (inv_ne_zero hs)
  rw [chosenPrefix,chosenHead,chosenSecond,scaledPrefix_back hs,dilate_add,
    dilate_offset (by decide : 20 ≤ 24),dilate_offset (by decide : 20 ≤ 24),
    dilate_back hs,dilate_back hs] at ht
  obtain ⟨h₁,h₂⟩ := hr.complex_unique ht
  have hn := pow_ne_zero (24-20) (inv_ne_zero hs)
  exact ⟨(mul_eq_zero.mp h₁).resolve_left hn,(mul_eq_zero.mp h₂).resolve_left hn⟩

theorem TailData.complex_lower (h : TailData Y d) :
    ¬complexProduct (chosenPrefix Y d).V (chosenSecond Y d) 0 := by
  intro hp
  have hs := (tailScale_pos h.negative).ne'
  have hm := (hp.constant ((tailScale d)^4)).scale (inv_ne_zero hs)
  rw [chosenPrefix,chosenSecond,scaledPrefix_back hs,dilate_offset (by decide : 20 ≤ 24),
    dilate_back hs,show (tailScale d)⁻¹^(24-20)*(tailScale d)^4=1 by
      rw [show 24-20=4 from rfl,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ hs)],map_one,one_mul,
    mul_zero,show dilate (tailScale d)⁻¹ 24 0=0 by simp [dilate]] at hm
  exact (seed_isolated ⟨_,Metric.ball_subset_closedBall h.box⟩).complex_lower hm

end
end StructureCompetition.PencilSelection
