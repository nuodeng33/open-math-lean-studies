module
public import DropUnion.AFiniteFactor
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial
noncomputable section

lemma ePlus_cap4 (E : ℝ[X]) (hE : E ∈ EPlus_sub) : HasCap 4 E := by
  obtain ⟨a,b,c,rfl⟩ := (mem_EPlus_iff E).mp hE
  exact hasCap_eplus a b c

lemma ePlus_constant_zero (E : ℝ[X]) (hE : E ∈ EPlus_sub) : E.coeff 0 = 0 := by
  obtain ⟨a,b,c,rfl⟩ := (mem_EPlus_iff E).mp hE
  simp [eplusPoly,Q_poly,S_poly]

lemma T_ePlus_cap12_zero (p : PrefixParams) {E : ℝ[X]} (hE : E ∈ EPlus_sub)
    (hcap : HasCap 12 (T_drop p*E)) : E=0 := by
  by_contra hn
  have hTdeg : (T_drop p).natDegree = 12 :=
    eq_natDegree_of_le_mem_support (natDegree_le_iff_coeff_eq_zero.mpr (hasCap_T p))
      (by rw [mem_support_iff,coeff_T_12]; norm_num)
  have hTn : T_drop p ≠ 0 := by
    intro hz
    have hz' := coeff_T_12 p
    rw [hz,coeff_zero] at hz'; norm_num at hz'
  have hdeg := natDegree_le_iff_coeff_eq_zero.mpr hcap
  rw [Polynomial.natDegree_mul hTn hn,hTdeg] at hdeg
  have hEd : E.natDegree = 0 := by omega
  have hlead : E.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hn
  rw [← coeff_natDegree,hEd,ePlus_constant_zero E hE] at hlead
  exact hlead rfl

def aN (p : PrefixParams) (q j : ℝ) (E : ℝ[X]) := C q*T_drop p+C j*H_drop p+E

lemma aN_cap (p : PrefixParams) (q j : ℝ) {E : ℝ[X]} (hE : E ∈ EPlus_sub) :
    HasCap 12 (aN p q j E) :=
  hasCap_add (hasCap_add (hasCap_C_mul _ (hasCap_T p))
      (hasCap_mono (by decide) (hasCap_C_mul _ (hasCap_H p))))
      (hasCap_mono (by decide) (ePlus_cap4 E hE))

lemma aN12 (p : PrefixParams) (q j : ℝ) {E : ℝ[X]} (hE : E ∈ EPlus_sub) :
    (aN p q j E).coeff 12=q := by
  simp only [aN,Polynomial.coeff_add,Polynomial.coeff_C_mul,coeff_T_12,
    hasCap_H p 12 (by decide),ePlus_cap4 E hE 12 (by decide),mul_one,mul_zero,add_zero]

lemma aM_cap16 (p : PrefixParams) (a b ω : ℝ) {P : ℝ[X]} (hP : P∈EPlus_sub) :
    HasCap 16 (M_A_poly p a b ω P) :=
  hasCap_mul (hasCap_add
    (hasCap_add (hasCap_T p) (hasCap_mono (by decide) (hasCap_C_mul _ (hasCap_H p))))
    (hasCap_mono (by decide) (ePlus_cap4 P hP))) (hasCap_monicQuartic a b)

lemma aOld_cap16 (p : PrefixParams) (a b ω : ℝ) {P v : ℝ[X]} (hP : P∈EPlus_sub)
    (hv : v∈aOld p a b ω P) : HasCap 16 v := by
  obtain ⟨v₁,hv₁,v₂,hv₂,rfl⟩ := Submodule.mem_sup.mp hv
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hv₂
  exact hasCap_add (hasCap_mono (by decide) (mem_V_sub_props p hv₁).1)
    (hasCap_smul c (aM_cap16 p a b ω hP))

theorem aSquare_q_positive_competitor (p : PrefixParams) {a b ω q j q' j' : ℝ} {P E E' : ℝ[X]}
    (hP : P ∈ EPlus_sub) (hE : E∈EPlus_sub) (hE' : E'∈EPlus_sub)
    (h_om : p.h+a-p.d0≠0) (hDab : p.D_guard a b≠0)
    (hq : 0<q) (hq' : 0≤q')
    (hdiff : aN p q j E ^2 - aN p q' j' E' ^2 ∈ aOld p a b ω P) :
    q'=q ∧ j'=j ∧
      (E'=E ∨ (j=q*ω ∧ ∃ t:ℝ, E=C q*P+C t*monicQuartic a b)) := by
  have hc := aOld_cap16 p a b ω hP hdiff
  have h24 := hc 24 (by decide)
  rw [Polynomial.coeff_sub,pow_two,pow_two,show (24:ℕ)=12+12 by decide,
    coeff_top_mul (aN_cap p q j hE) (aN_cap p q j hE),
    coeff_top_mul (aN_cap p q' j' hE') (aN_cap p q' j' hE'),
    aN12 p q j hE,aN12 p q' j' hE'] at h24
  have hqq : q'=q := by nlinarith
  subst q'
  let F := C (j-j')*H_drop p+(E-E')
  have hFcap : HasCap 8 F := hasCap_add (hasCap_C_mul _ (hasCap_H p))
    (hasCap_mono (by decide) (hasCap_sub (ePlus_cap4 E hE) (ePlus_cap4 E' hE')))
  have hF8 : F.coeff 8=j-j' := by
    simp only [F,Polynomial.coeff_add,Polynomial.coeff_sub,Polynomial.coeff_C_mul,
      coeff_H_8,ePlus_cap4 E hE 8 (by decide),ePlus_cap4 E' hE' 8 (by decide),mul_one,sub_self,add_zero]
  have hd : aN p q j E ^2-aN p q j' E' ^2=(aN p q j E+aN p q j' E')*F := by
    unfold aN F; simp only [map_sub]; ring
  have h20 := hc 20 (by decide)
  rw [hd,show (20:ℕ)=12+8 by decide,coeff_top_mul
    (hasCap_add (aN_cap p q j hE) (aN_cap p q j' hE')) hFcap,
    Polynomial.coeff_add,aN12 p q j hE,aN12 p q j' hE',hF8] at h20
  have hjj : j'=j := by nlinarith
  subst j'
  refine ⟨rfl,rfl,?_⟩
  by_cases hsame : E'=E
  · exact Or.inl hsame
  right
  obtain ⟨v,hv,w,hw,hvw⟩ := Submodule.mem_sup.mp hdiff
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
  let e := monicQuartic a b
  let G := C (2*q)*(E-E')-C c*e
  have he : e ∈ EPlus_sub := (mem_EPlus_iff _).mpr ⟨1,a,b,by simp [e,monicQuartic,eplusPoly]⟩
  have hG : G∈EPlus_sub := by
    unfold G
    rw [←poly_smul,←poly_smul]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.sub_mem _ hE hE'))
      (Submodule.smul_mem _ _ he)
  let R := (C (2*j)*H_drop p+E+E')*(E-E')-C c*(C ω*H_drop p+P)*e
  have hR : HasCap 12 R := by
    unfold R
    refine hasCap_sub (hasCap_mul (d₁:=8) (d₂:=4) ?_ ?_) (hasCap_mul (d₁:=8) ?_ (hasCap_monicQuartic a b))
    · exact hasCap_add (hasCap_add (hasCap_C_mul _ (hasCap_H p))
        (hasCap_mono (by decide) (ePlus_cap4 E hE))) (hasCap_mono (by decide) (ePlus_cap4 E' hE'))
    · exact hasCap_sub (ePlus_cap4 E hE) (ePlus_cap4 E' hE')
    · exact hasCap_C_mul _ (hasCap_add (hasCap_C_mul _ (hasCap_H p))
        (hasCap_mono (by decide) (ePlus_cap4 P hP)))
  have hform : T_drop p*G+R=v := by
    have hv_eq : v=aN p q j E^2-aN p q j E'^2-c • M_A_poly p a b ω P := by rw [←hvw]; ring
    rw [hv_eq,poly_smul]
    unfold aN M_A_poly G R e
    simp only [map_mul,map_ofNat]
    ring
  have hTG : HasCap 12 (T_drop p*G) := by
    have heq : T_drop p*G=v-R := by rw [←hform]; ring
    rw [heq]
    exact hasCap_sub (mem_V_sub_props p hv).1 hR
  have hGzero := T_ePlus_cap12_zero p hG hTG
  have hrelation : C (2*q)*(E-E')=C c*e := sub_eq_zero.mp hGzero
  have hcne : c≠0 := by
    intro hz
    rw [hz,map_zero,zero_mul] at hrelation
    exact hsame (sub_eq_zero.mp ((mul_eq_zero.mp hrelation).resolve_left (by simp [hq.ne']))).symm
  have hqne : (2*q:ℝ)≠0 := by positivity
  have hrelation' : E-E'=C (c/(2*q))*e := by
    have hh := congrArg (fun z : ℝ[X] => C ((2*q)⁻¹)*z) hrelation
    simpa only [←mul_assoc,←map_mul,inv_mul_cancel₀ hqne, map_one,one_mul,
      div_eq_inv_mul] using hh
  let W := C (j-q*ω)*H_drop p+(C (1/2:ℝ)*(E+E')-C q*P)
  have hWlow : C (1/2:ℝ)*(E+E')-C q*P ∈ EPlus_sub := by
    rw [←poly_smul,←poly_smul]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.add_mem _ hE hE'))
      (Submodule.smul_mem _ _ hP)
  have hW : e*W∈V_sub p := by
    have hh : v=C (c/q)*(e*W) := by
      have h := hvw
      rw [poly_smul,hd] at h
      change v+C c*M_A_poly p a b ω P=(aN p q j E+aN p q j E')*(C (j-j)*H_drop p+(E-E')) at h
      simp only [sub_self,map_zero,zero_mul,zero_add] at h
      rw [hrelation'] at h
      have hh := congrArg (fun x : ℝ[X]=>x-C c*M_A_poly p a b ω P) h
      simp only [add_sub_cancel_right] at hh
      let t : ℝ := c/(2*q)
      have hct : c=t*(2*q) := by dsimp [t]; field_simp
      have hcq : c/q=t*2 := by dsimp [t]; field_simp
      have hCct : C c=C t*C (2*q) := by rw [←map_mul,hct]
      have hCcq : C (c/q)=C t*2 := by rw [←map_ofNat C 2,←map_mul,hcq]
      have hhalf : (2:ℝ[X])*C (1/2:ℝ)=1 := by
        rw [←map_ofNat C 2,←map_mul]
        norm_num
      have hW2 : (2:ℝ[X])*W=C (2*j)*H_drop p+E+E'-C (2*q)*(C ω*H_drop p+P) := by
        unfold W
        simp only [mul_add,mul_sub,←mul_assoc,hhalf,one_mul]
        simp only [map_mul,map_sub,map_ofNat]
        ring
      rw [hh,hCct,hCcq]
      change (aN p q j E+aN p q j E')*(C t*e)-C t*C (2*q)*M_A_poly p a b ω P =
        C t*2*(e*W)
      rw [show C t*2*(e*W)=C t*e*(2*W) by ring,hW2]
      unfold aN M_A_poly
      simp only [map_mul,map_ofNat]
      dsimp [e]
      ring
    have hmem := hv
    rw [hh,←poly_smul] at hmem
    have hm := Submodule.smul_mem _ (c/q)⁻¹ hmem
    rw [smul_smul,inv_mul_cancel₀ (div_ne_zero hcne hq.ne'),one_smul] at hm
    exact hm
  obtain ⟨hjguard,hEguard⟩ := aQuartic_factor_unique p h_om hDab hWlow hW
  refine ⟨sub_eq_zero.mp hjguard, c/(4*q),?_⟩
  -- E + E' = 2q P, E - E' = c/(2q) e
  have hsum : C (1/2:ℝ)*(E+E')=C q*P := sub_eq_zero.mp hEguard
  have hhalf : C (1/2:ℝ)*(2:ℝ[X])=1 := by
    rw [←map_ofNat C 2,←map_mul]; norm_num
  calc
    E = C (1/2:ℝ)*(E+E')+C (1/2:ℝ)*(E-E') := by
      rw [←mul_add,show E+E'+(E-E')=2*E by ring,←mul_assoc,hhalf,one_mul]
    _ = C q*P+C (c/(4*q))*e := by
      rw [hsum,hrelation',←mul_assoc,←map_mul]
      have hsc : (1/2:ℝ)*(c/(2*q))=c/(4*q) := by field_simp; ring
      rw [hsc]
#print axioms aSquare_q_positive_competitor
end
end MultiplicationBudget.DropUnion
