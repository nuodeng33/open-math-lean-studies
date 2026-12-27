import SixthBranchShift

/-! Dilation of the entire original chart, including the free constant
and the two independent displacements. All eleven rows use the same
monic factors on each side of the identity. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket
open MF25.ReflectionSixthPacket.Dilation
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 28000

variable {K : Type} [Field K] [CharZero K] {ρ : K}

def dilate (ρ : K) (w : RowInput K) : RowInput K :=
  ⟨ρ^2*w.a,ρ^3*w.b,ρ^4*w.d,ρ^6*w.f,ρ^7*w.g,ρ^4*w.x,
    ρ^8*w.t,ρ^8*w.u,ρ^12*w.c,ρ^10*w.s,ρ^11*w.r⟩

omit [CharZero K] in
theorem scale_sub (ρ : K) (n : ℕ) (p q : K[X]) :
    scale ρ n (p-q)=scale ρ n p-scale ρ n q := by
  rw [scale,sub_comp,mul_sub]
  rfl

variable {Y : K[X]} (hρ : ρ≠0) (hy : Centered Y 32) (w : RowInput K)
include hρ hy

theorem section_dilates :
    sectionT (scale ρ 32 Y) (dilate ρ w)=scale ρ 12 (sectionT Y w) := by
  let P := w.x*hOf Y (T3 Y w)
  have h : (dilate ρ w).x*hOf (scale ρ 32 Y) (T3 (scale ρ 32 Y) (dilate ρ w))=ρ^9*P := by
    change (ρ^4*w.x)*hOf (scale ρ 32 Y) (T3 (scale ρ 32 Y) (scaledInputs ρ w))=_
    rw [third_step hρ hy,fifth hρ hy (T3_center Y w)]
    unfold P
    ring
  rw [←Source.recovers_section,h,←Source.recovers_section Y]
  exact section_prefix hρ hy w P

theorem VW_dilate :
    secV (scale ρ 32 Y) (dilate ρ w)=scale ρ 8 (secV Y w) ∧
    secW (scale ρ 32 Y) (dilate ρ w)=scale ρ 4 (secW Y w) := by
  rw [secV,secW,section_dilates hρ hy]
  exact ⟨(big hρ (section_center Y w)).1,(small hρ hy (section_center Y w)).1⟩

theorem C_dilates : secC (scale ρ 32 Y) (dilate ρ w)=scale ρ 8 (secC Y w) := by
  rw [secC,secC,(VW_dilate hρ hy w).1,(VW_dilate hρ hy w).2,cFactor,cFactor,
    lowCorr,lowCorr,wbar_scale hρ,scale_sub,Dilation.add,Dilation.constant,
    show scale ρ 8 (C w.x*wbar (secV Y w) (secW Y w))=
      C (ρ^4*w.x)*scale ρ 4 (wbar (secV Y w) (secW Y w)) from times ρ 4 4 _ _]
  rfl

theorem D_dilates : secD (scale ρ 32 Y) (dilate ρ w)=scale ρ 12 (secD Y w) := by
  rw [secD,section_dilates hρ hy,(VW_dilate hρ hy w).2]
  exact d_scale hρ _ _ _ _ _ _

theorem R_dilates : secR (scale ρ 32 Y) (dilate ρ w)=scale ρ 32 (secR Y w) := by
  rw [secR,D_dilates hρ hy]
  exact (division hρ (secD_center hy w) (by decide) 20 Y).2

theorem Q_dilates : secQuot (scale ρ 32 Y) (dilate ρ w)=scale ρ 20 (secQuot Y w) := by
  rw [secQuot,D_dilates hρ hy]
  exact (division hρ (secD_center hy w) (by decide) 20 Y).1

theorem S_dilates : secS (scale ρ 32 Y) (dilate ρ w)=scale ρ 20 (secS Y w) := by
  rw [secS,Q_dilates hρ hy,C_dilates hρ hy]
  exact (division hρ (secC_center hy w) (by decide) 12 _).2

theorem Rsub_dilates : secRsub (scale ρ 32 Y) (dilate ρ w)=scale ρ 32 (secRsub Y w) := by
  rw [secRsub,secRsub,secBeta,secBeta,R_dilates hρ hy,C_dilates hρ hy,scale_sub,
    exact_slot hρ 32 8 (by decide)]
  exact congrArg (fun p => scale ρ 32 (secR Y w)-p) (times ρ 24 8 _ _).symm

theorem rows_dilate (h : rows Y w=0) : rows (scale ρ 32 Y) (dilate ρ w)=0 := by
  have e₁ (i : ℕ) (hi : i≤20) (hzero : (secS Y w).coeff i=0) :
      (secS (scale ρ 32 Y) (dilate ρ w)).coeff i=0 := by
    rw [S_dilates hρ hy,exact_slot hρ _ _ hi,hzero,mul_zero]
  have e₂ (i : ℕ) (hi : i≤32) (hzero : (secRsub Y w).coeff i=0) :
      (secRsub (scale ρ 32 Y) (dilate ρ w)).coeff i=0 := by
    rw [Rsub_dilates hρ hy,exact_slot hρ _ _ hi,hzero,mul_zero]
  funext j
  fin_cases j
  · exact e₁ 7 (by decide) (congrFun h 0)
  · exact e₁ 6 (by decide) (congrFun h 1)
  · exact e₁ 5 (by decide) (congrFun h 2)
  · exact e₁ 3 (by decide) (congrFun h 3)
  · exact e₂ 11 (by decide) (congrFun h 4)
  · exact e₂ 10 (by decide) (congrFun h 5)
  · exact e₂ 9 (by decide) (congrFun h 6)
  · exact e₂ 7 (by decide) (congrFun h 7)
  · exact e₂ 6 (by decide) (congrFun h 8)
  · exact e₂ 5 (by decide) (congrFun h 9)
  · exact e₂ 3 (by decide) (congrFun h 10)

#print axioms section_dilates
#print axioms VW_dilate
#print axioms C_dilates
#print axioms D_dilates
#print axioms Q_dilates
#print axioms S_dilates
#print axioms Rsub_dilates
#print axioms rows_dilate
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
