import FirstPeakHead
import FirstPeakCompact
import FirstTenthG
import FirstNinth

/-! Apply the monomial exclusions only after descent to the actual
odd residue field. At the tenth head the sixth remainder is forced
to vanish before the finite exclusions are invoked. The ninth head
uses the six checked input batches in FirstNinthFinal. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open MF25.ReflectionSixthPacket Source
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 35000
variable {K : Type} [Field K] [CharZero K]

theorem monomial_f (w : RowInput K) (hb : w.b=0) (hg : w.g≠0)
    (e : rows (X^32) w=0) : w.f=0 := by
  let Y := (X:K[X])^32
  have hy : Centered Y 32 := by
    have h := NormalB.target_top (fun _ : Fin 31 => (0:K))
    simpa [NormalB.target,NormalB.series,Y] using h
  have ph : hOf Y (sectionT Y w)=0 := by
    have z := (actual_second_H_constant hy w).2.2.2.2
    norm_num [Y,hb,coeff_X_pow] at z
    exact z
  have p : (pOf Y (sectionT Y w)).coeff 11=0 := by
    rw [(sectionT_ok hy w).P11,ph,mul_zero]
  have a : prefixT Y w 0=sectionT Y w := by
    rw [←p,(sectionT_ok hy w).P11,section_h hy,recovers_section]
  have j : (trial Y w 0).J=0 := by
    have z := (Head.main w 0).2.1
    simpa [hb] using z
  have n : (trial Y w 0).N= -2*w.f*w.g/3 := by
    have z := (Head.main w 0).2.2
    rw [hb] at z
    norm_num at z
    change (trial ((X:K[X])^32) w 0).N=_
    rw [z]
    ring
  rw [trial,a] at j n
  have h7 : w.x*Constant.J Y w-Constant.N Y w=0 :=
    (Constant.seventh_identity hy w).symm.trans (congrFun e 0)
  change (lOf Y (sectionT Y w)).coeff 3-(secW Y w).coeff 2*w.g-(secW Y w).coeff 1*w.f=0 at j
  change (secV Y w).coeff 4*0-(pOf Y (sectionT Y w)).coeff 7= -2*w.f*w.g/3 at n
  rw [Constant.J,Constant.N,j,p,n] at h7
  have g : w.f*w.g=0 := by linear_combination 3*h7/2
  exact (mul_eq_zero.mp g).resolve_right hg

variable [Algebra PencilField K] {A : ValuationSubring K}
    {q : FirstPlaces} {σ : FirstEmb K} {ρ : K}

theorem Passage.tenth_finite (hc : CenteredAtZero A.valuation)
    (hs : supports A.valuation q σ) (hf : Odd (firstInertia q))
    (h : Passage A.valuation (original K σ) ρ)
    (ha : ((highCoeffs (original K σ).val).atScale ρ).a=1)
    (hb : A.valuation ((highCoeffs (original K σ).val).atScale ρ).b<1)
    (hg : A.valuation (ρ^7*(originalRows (original K σ).val).G)=1) :
    ¬Compact A.valuation (inputAt (original K σ) ρ) := by
  intro compact
  obtain ⟨u,e,k⟩ := h.descend hc hs compact (Or.inl ha)
  obtain ⟨ind,odd⟩ := odd_labels q hf
  have a : u.a≠0 := fun eq => ((k 0).mp eq).ne ((congrArg A.valuation ha).trans (map_one _))
  have b : u.b=0 := (k 1).mpr hb
  have g : u.g≠0 := fun eq => ((k 4).mp eq).ne hg
  exact TenthG.independent_free_tenthg (peakY q) ind odd u a b (monomial_f u b g e) g
    (fun j => congrFun e j)

theorem Passage.ninth_finite (verified : Ninth.SixInputs)
    (hc : CenteredAtZero A.valuation) (hs : supports A.valuation q σ)
    (hf : Odd (firstInertia q)) (h : Passage A.valuation (original K σ) ρ)
    (ha : A.valuation ((highCoeffs (original K σ).val).atScale ρ).a<1)
    (hb : ((highCoeffs (original K σ).val).atScale ρ).b=1) :
    ¬Compact A.valuation (inputAt (original K σ) ρ) := by
  intro compact
  obtain ⟨u,e,k⟩ := h.descend hc hs compact (Or.inr hb)
  obtain ⟨ind,odd⟩ := odd_labels q hf
  have a : u.a=0 := (k 0).mpr ha
  have b : u.b≠0 := fun eq => ((k 1).mp eq).ne ((congrArg A.valuation hb).trans (map_one _))
  exact Ninth.independent_free_ninth_of_six verified (peakY q) ind odd u a b
    (fun j => congrFun e j)

#print axioms monomial_f
#print axioms Passage.tenth_finite
#print axioms Passage.ninth_finite
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
