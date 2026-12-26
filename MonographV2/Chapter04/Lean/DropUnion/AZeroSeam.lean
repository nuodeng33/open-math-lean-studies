module
public import DropUnion.ACLowSeparation
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial
noncomputable section

lemma ePlus_monicQuartic (a b : ℝ) : monicQuartic a b∈EPlus_sub :=
  (mem_EPlus_iff _).mpr ⟨1,a,b,by simp [monicQuartic,eplusPoly]⟩

lemma monicQuartic4 (a b : ℝ) : (monicQuartic a b).coeff 4=1 := by
  simp [monicQuartic,Q_poly,S_poly,Polynomial.coeff_X_pow]

/-- At q=0 the fifth A line cannot absorb a nonzero difference of octic squares
when the original fourth-gate determinant is nonzero. -/
theorem aZeroSquare_iff_V (p : PrefixParams) (hD : p.D0_drop≠0)
    (a b ω j j' : ℝ) {P E E' : ℝ[X]}
    (hP : P∈EPlus_sub) (hE : E∈EPlus_sub) (hE' : E'∈EPlus_sub) :
    lowN p j E ^2-lowN p j' E'^2∈aOld p a b ω P ↔
    lowN p j E ^2-lowN p j' E'^2∈V_sub p := by
  constructor
  · intro hEq
    obtain ⟨v,hv,w,hw,hvw⟩ := Submodule.mem_sup.mp hEq
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
    let e := monicQuartic a b
    have he : e∈EPlus_sub := ePlus_monicQuartic a b
    let R := lowTail p j E-lowTail p j' E'-C c*((C ω*H_drop p+P)*e)
    have htail : HasCap 12 ((C ω*H_drop p+P)*e) :=
      hasCap_mul (hasCap_add (hasCap_C_mul _ (hasCap_H p))
        (hasCap_mono (by decide) (ePlus_cap4 P hP))) (ePlus_cap4 e he)
    have htail11 : ((C ω*H_drop p+P)*e).coeff 11=0 := by
      have hprod : HasCap 8 (P*e) := hasCap_mul (ePlus_cap4 P hP) (ePlus_cap4 e he)
      rw [add_mul,mul_assoc,Polynomial.coeff_add,Polynomial.coeff_C_mul,
        H_ePlus_coeff11 p he,hprod 11 (by decide),mul_zero,zero_add]
    have htailC : HasCap 12 (C c*((C ω*H_drop p+P)*e)) ∧
      (C c*((C ω*H_drop p+P)*e)).coeff 11=0 :=
      ⟨hasCap_C_mul _ htail,by rw [Polynomial.coeff_C_mul,htail11,mul_zero]⟩
    have hR : HasCap 12 R ∧ R.coeff 11=0 :=
      cap12_zero11_sub (cap12_zero11_sub (lowTail_spec p j hE) (lowTail_spec p j' hE')) htailC
    have hform : T_drop p*(-C c*e)+C (j^2-j'^2)*H_drop p^2+R=v := by
      have hv_eq : v=lowN p j E^2-lowN p j' E'^2-c • M_A_poly p a b ω P := by rw [←hvw]; ring
      rw [hv_eq,lowN_square p j E,lowN_square p j' E',poly_smul]
      unfold R e M_A_poly
      simp only [map_sub]; ring
    have heG : -C c * e ∈ EPlus_sub := by
      rw [←map_neg,←poly_smul] -- rewrite the scalar sign, then use the span
      exact Submodule.smul_mem _ _ he
    have hmem : T_drop p*(-C c*e)+C (j^2-j'^2)*H_drop p^2+R∈V_sub p := hform ▸ hv
    obtain ⟨hz,_⟩ := T_ePlus_Hsq_separate p hD heG _ hR.1 hR.2 hmem
    have hc : c=0 := by
      have hh := congrArg (fun x : ℝ[X]=>x.coeff 4) hz
      rw [neg_mul,Polynomial.coeff_neg,Polynomial.coeff_C_mul,
        show e.coeff 4=1 from monicQuartic4 a b,Polynomial.coeff_zero,mul_one] at hh
      linarith
    subst c
    simp only [zero_smul,add_zero] at hvw
    rw [←hvw]; exact hv
  · exact fun h => Submodule.mem_sup_left h

lemma L0_ePlus (p : PrefixParams) : L0_drop p∈EPlus_sub :=
  (mem_EPlus_iff _).mpr ⟨1,p.delta,p.eps,by simp [L0_drop,eplusPoly]⟩

def lowCpart (p : PrefixParams) (k l m : ℝ) :=
  C k*L0_drop p+C l*S_poly+C m*X

lemma lowCpart_mem (p : PrefixParams) (k l m : ℝ) : lowCpart p k l m∈EPlus_sub := by
  have hS : S_poly∈EPlus_sub := Submodule.subset_span (by simp)
  have hX : (X:ℝ[X])∈EPlus_sub := Submodule.subset_span (by simp)
  unfold lowCpart
  rw [←poly_smul,←poly_smul,←poly_smul]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (L0_ePlus p))
    (Submodule.smul_mem _ _ hS)) (Submodule.smul_mem _ _ hX)

lemma lowN_Csquare (p : PrefixParams) (j k l m : ℝ) :
    lowN p j (lowCpart p k l m)^2=cSquare p j k l m := by
  unfold lowN lowCpart cSquare; ring

/-- Actual A q=0,j>0 seam competitor: q' is forced to zero before the original
C square coordinate recovery is applied. The competitor is allowed on an excluded locus. -/
theorem aZero_q_seam_unique (p : PrefixParams) (hD : p.D0_drop≠0)
    (a b ω : ℝ) {P : ℝ[X]} (hP : P∈EPlus_sub)
    {j k l m q' j' k' l' m' : ℝ} (hj : 0<j) (hj' : 0≤j')
    (hg : cGuard1 p j l≠0 ∨ cGuard2 p j m≠0)
    (hEq : aN p 0 j (lowCpart p k l m)^2 -
      aN p q' j' (lowCpart p k' l' m')^2 ∈ aOld p a b ω P) :
    q'=0 ∧ j'=j ∧ k'=k ∧ l'=l ∧ m'=m := by
  have h24 := aOld_cap16 p a b ω hP hEq 24 (by decide)
  rw [Polynomial.coeff_sub,pow_two,pow_two,show (24:ℕ)=12+12 by decide,
    coeff_top_mul (aN_cap p 0 j (lowCpart_mem p k l m)) (aN_cap p 0 j (lowCpart_mem p k l m)),
    coeff_top_mul (aN_cap p q' j' (lowCpart_mem p k' l' m')) (aN_cap p q' j' (lowCpart_mem p k' l' m')),
    aN12 p 0 j (lowCpart_mem p k l m),aN12 p q' j' (lowCpart_mem p k' l' m')] at h24
  have hq' : q'=0 := by nlinarith
  subst q'
  have hh : lowN p j (lowCpart p k l m)^2-lowN p j' (lowCpart p k' l' m')^2 ∈ aOld p a b ω P := by
    simpa [aN,lowN] using hEq
  have hm := (aZeroSquare_iff_V p hD a b ω j j' hP (lowCpart_mem p k l m) (lowCpart_mem p k' l' m')).mp hh
  rw [lowN_Csquare,lowN_Csquare] at hm
  exact ⟨rfl,cSquare_unique_positive p hD hj hj' hg hm⟩

#print axioms aZeroSquare_iff_V
#print axioms aZero_q_seam_unique
end
end MultiplicationBudget.DropUnion
