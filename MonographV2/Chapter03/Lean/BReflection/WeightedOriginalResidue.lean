module
public import BReflection.AdicRootExtension
public import BReflection.WeightedInitialForm
@[expose] public section
namespace MultiplicationBudget.BReflection
open IsLocalRing
noncomputable section

theorem weighted_ratio_invariant {ι L : Type*} [Fintype ι] [Field L]
    (w a b : ι→ℕ) (ρ : L) (hρ : ρ≠0) (x z : ι→L)
    (hs : ∀ i,x i=ρ^(w i)*z i)
    (he : weightedNatDegree w a=weightedNatDegree w b) :
    (∏ i,x i^(a i))/(∏ i,x i^(b i))=(∏ i,z i^(a i))/(∏ i,z i^(b i)) := by
  rw [weighted_monomial_scale ρ w a x z hs,weighted_monomial_scale ρ w b x z hs,he]
  exact mul_div_mul_left _ _ (pow_ne_zero _ hρ)

theorem weighted_ratio_residue_transport {ι K L Γ Δ : Type*} [Fintype ι] [Field K] [Field L]
    [Algebra K L] [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Δ]
    (v : Valuation K Γ) (V : Valuation L Δ) [v.HasExtension V]
    (w a b : ι→ℕ) (ρ : L) (hρ : ρ≠0) (x : ι→K) (z : ι→V.valuationSubring)
    (hs : ∀ i,algebraMap K L (x i)=ρ^(w i)*(z i:L))
    (he : weightedNatDegree w a=weightedNatDegree w b)
    (hint : V ((∏ i,(z i:L)^(a i))/(∏ i,(z i:L)^(b i)))≤1) :
    ∃ t : v.valuationSubring, ∃ u : V.valuationSubring,
      (t:K)=(∏ i,x i^(a i))/(∏ i,x i^(b i)) ∧
      (u:L)=(∏ i,(z i:L)^(a i))/(∏ i,(z i:L)^(b i)) ∧
      algebraMap (ResidueField v.valuationSubring) (ResidueField V.valuationSubring) (residue _ t)=residue _ u := by
  let rat : K:=(∏ i,x i^(a i))/(∏ i,x i^(b i))
  let u : V.valuationSubring:=⟨(∏ i,(z i:L)^(a i))/(∏ i,(z i:L)^(b i)),hint⟩
  have hmap : algebraMap K L rat=(u:L) := by
    change algebraMap K L ((∏ i,x i^(a i))/(∏ i,x i^(b i)))=_
    simp only [map_div₀,map_prod,map_pow]
    exact weighted_ratio_invariant w a b ρ hρ (fun i=>algebraMap K L (x i)) (fun i=>(z i:L)) hs he
  have hrat : v rat≤1 := (Valuation.HasExtension.val_map_le_one_iff v V rat).mp (by rw [hmap]; exact u.property)
  let t : v.valuationSubring:=⟨rat,hrat⟩
  have hu : algebraMap v.valuationSubring V.valuationSubring t=u := Subtype.ext hmap
  refine ⟨t,u,rfl,rfl,?_⟩
  rw [Valuation.HasExtension.algebraMap_residue_eq_residue_algebraMap v V,hu]

theorem ratio_integral_of_unit_denominator {ι L Γ : Type*} [Fintype ι] [Field L]
    [LinearOrderedCommGroupWithZero Γ] (V : Valuation L Γ)
    (a b : ι→ℕ) (z : ι→V.valuationSubring)
    (hb : V (∏ i,(z i:L)^(b i))=1) :
    V ((∏ i,(z i:L)^(a i))/(∏ i,(z i:L)^(b i)))≤1 := by
  rw [V.map_div,hb,div_one]
  have h : V ((∏ i,z i^(a i) : V.valuationSubring):L)≤1 := (∏ i,z i^(a i) : V.valuationSubring).property
  change V (V.valuationSubring.subtype (∏ i,z i^(a i)))≤1 at h
  simpa only [map_prod,map_pow,ValuationSubring.subtype_apply] using h

theorem original_residue_nonsquare_reflect {K L Γ Δ : Type*} [Field K] [Field L] [Algebra K L]
    [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Δ]
    (v : Valuation K Γ) (V : Valuation L Δ) [v.HasExtension V]
    (d : ResidueField v.valuationSubring) (hd : ¬IsSquare d)
    (t : ResidueField v.valuationSubring) :
    (algebraMap (ResidueField v.valuationSubring) (ResidueField V.valuationSubring) t)^2≠
      algebraMap (ResidueField v.valuationSubring) (ResidueField V.valuationSubring) d := by
  intro h
  have h' : t^2=d := (algebraMap (ResidueField v.valuationSubring) (ResidueField V.valuationSubring)).injective (by simpa only [map_pow] using h)
  exact hd ⟨t,by rw [←h',pow_two]⟩

theorem original_residue_relation_reflect {ι K L Γ Δ : Type*} [Field K] [Field L] [Algebra K L]
    [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Δ]
    (v : Valuation K Γ) (V : Valuation L Δ) [v.HasExtension V]
    (P : MvPolynomial ι (ResidueField v.valuationSubring))
    (x : ι→ResidueField v.valuationSubring)
    (h : P.eval₂ (algebraMap (ResidueField v.valuationSubring) (ResidueField V.valuationSubring))
      (fun i=>algebraMap _ _ (x i))=0) : MvPolynomial.eval x P=0 := by
  apply (algebraMap (ResidueField v.valuationSubring) (ResidueField V.valuationSubring)).injective
  rw [MvPolynomial.eval₂_comp,map_zero]
  exact h
#print axioms weighted_ratio_residue_transport
#print axioms original_residue_nonsquare_reflect
#print axioms original_residue_relation_reflect
end
end MultiplicationBudget.BReflection
