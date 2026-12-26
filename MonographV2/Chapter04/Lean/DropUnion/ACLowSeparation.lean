module
public import DropUnion.AActualSquare
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial
noncomputable section

lemma H_ePlus_coeff11 (p : PrefixParams) {E : ℝ[X]} (hE : E∈EPlus_sub) :
    (H_drop p*E).coeff 11=0 := by
  obtain ⟨a,b,c,rfl⟩ := (mem_EPlus_iff E).mp hE
  have he : H_drop p * eplusPoly a b c =
    C a*X^12+C (p.h*a+b)*X^10+C (p.B*a+c)*X^9+C (p.h*b)*X^8+
      C (p.chi*a+p.B*b+p.h*c)*X^7+C (p.B*c)*X^6+
      C (p.chi*b)*X^5+C (p.chi*c)*X^4 := by
    unfold H_drop eplusPoly Q_poly S_poly
    simp only [map_add,map_mul]; ring
  rw [he]
  simp only [Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow]
  norm_num

lemma mem_K0_ePlus (p : PrefixParams) : K0_drop p ∈ EPlus_sub :=
  (mem_EPlus_iff _).mpr ⟨1,p.h-p.delta,p.B-p.eps,by simp [K0_drop,eplusPoly]⟩

lemma cap12_zero11_add {R S : ℝ[X]} (hR : HasCap 12 R ∧ R.coeff 11=0)
    (hS : HasCap 12 S ∧ S.coeff 11=0) :
    HasCap 12 (R+S) ∧ (R+S).coeff 11=0 :=
  ⟨hasCap_add hR.1 hS.1,by rw [Polynomial.coeff_add,hR.2,hS.2,zero_add]⟩

lemma cap12_zero11_sub {R S : ℝ[X]} (hR : HasCap 12 R ∧ R.coeff 11=0)
    (hS : HasCap 12 S ∧ S.coeff 11=0) :
    HasCap 12 (R-S) ∧ (R-S).coeff 11=0 :=
  ⟨hasCap_sub hR.1 hS.1,by rw [Polynomial.coeff_sub,hR.2,hS.2,sub_self]⟩

/-- Original row-11 separator: the T·E^+ columns and H² contribution are recovered
even against every residual polynomial of cap12 with zero row11. -/
theorem T_ePlus_Hsq_separate (p : PrefixParams) (hD : p.D0_drop≠0)
    {E R : ℝ[X]} (hE : E∈EPlus_sub) (α : ℝ)
    (hR : HasCap 12 R) (hR11 : R.coeff 11=0)
    (hm : T_drop p*E+C α*H_drop p^2+R∈V_sub p) : E=0 ∧ α=0 := by
  let K := K0_drop p
  let W := H_drop p^2-T_drop p*K-C (p.delta^2)*T_drop p
  let G := E+C α*K
  have hW : HasCap 11 W ∧ W.coeff 11=p.D0_drop := H_sq_sub_T_K0_row11 p
  have hG : G∈EPlus_sub := by
    unfold G
    rw [←poly_smul]
    exact Submodule.add_mem _ hE (Submodule.smul_mem _ _ (mem_K0_ePlus p))
  have heq : T_drop p*E+C α*H_drop p^2+R =
    T_drop p*G+C α*W+C (α*p.delta^2)*T_drop p+R := by
      unfold G W
      simp only [map_mul]; ring
  have hcap := (mem_V_sub_props p hm).1
  rw [heq] at hcap
  have hrest : HasCap 12 (C α*W+C (α*p.delta^2)*T_drop p+R) :=
    hasCap_add (hasCap_add (hasCap_mono (by decide) (hasCap_C_mul _ hW.1))
      (hasCap_C_mul _ (hasCap_T p))) hR
  have hTG : HasCap 12 (T_drop p*G) := by
    intro k hk
    have h := hcap k hk
    have he' := hrest k hk
    rw [Polynomial.coeff_add,Polynomial.coeff_add,Polynomial.coeff_add] at h
    rw [Polynomial.coeff_add,Polynomial.coeff_add] at he'
    linarith
  have hG0 := T_ePlus_cap12_zero p hG hTG
  rw [heq,hG0,mul_zero,zero_add] at hm
  have h11 := (mem_V_sub_props p hm).2.1
  rw [Polynomial.coeff_add,Polynomial.coeff_add,Polynomial.coeff_C_mul,
    Polynomial.coeff_C_mul,hW.2,coeff_T_11,hR11,mul_zero,add_zero,add_zero] at h11
  have hα : α=0 := (mul_eq_zero.mp h11).resolve_right hD
  subst α
  simpa [G] using hG0

def lowN (p : PrefixParams) (j : ℝ) (E : ℝ[X]) := C j*H_drop p+E

def lowTail (p : PrefixParams) (j : ℝ) (E : ℝ[X]) := C (2*j)*(H_drop p*E)+E^2

lemma lowN_cap8 (p : PrefixParams) (j : ℝ) {E : ℝ[X]} (hE : E∈EPlus_sub) :
    HasCap 8 (lowN p j E) :=
  hasCap_add (hasCap_C_mul _ (hasCap_H p)) (hasCap_mono (by decide) (ePlus_cap4 E hE))

lemma lowN8 (p : PrefixParams) (j : ℝ) {E : ℝ[X]} (hE : E∈EPlus_sub) :
    (lowN p j E).coeff 8=j := by
  simp only [lowN,Polynomial.coeff_add,Polynomial.coeff_C_mul,coeff_H_8,mul_one,
    ePlus_cap4 E hE 8 (by decide),add_zero]

lemma lowN_square (p : PrefixParams) (j : ℝ) (E : ℝ[X]) :
    lowN p j E^2=C (j^2)*H_drop p^2+lowTail p j E := by
  unfold lowN lowTail
  simp only [map_mul,map_pow,map_ofNat]; ring

lemma lowTail_spec (p : PrefixParams) (j : ℝ) {E : ℝ[X]} (hE : E∈EPlus_sub) :
    HasCap 12 (lowTail p j E) ∧ (lowTail p j E).coeff 11=0 := by
  have hsq : HasCap 8 (E^2) := by rw [pow_two]; exact hasCap_mul (ePlus_cap4 E hE) (ePlus_cap4 E hE)
  refine ⟨hasCap_add (hasCap_C_mul _ (hasCap_mul (hasCap_H p) (ePlus_cap4 E hE)))
    (hasCap_mono (by decide) hsq),?_⟩
  simp only [lowTail,Polynomial.coeff_add,Polynomial.coeff_C_mul,H_ePlus_coeff11 p hE,
    hsq 11 (by decide),mul_zero,add_zero]

def cFifth (p : PrefixParams) (M N : ℝ[X]) := (T_drop p+M)^2-N^2

/-- The actual C fifth-space square/mean normal form: equality modulo V recovers the
four mean coordinates (represented by M), and reduces precisely to square equality modulo V. -/
theorem cFifth_mean_recovery (p : PrefixParams) (hD : p.D0_drop≠0)
    (j j' n n' : ℝ) {E E' F F' : ℝ[X]}
    (hE : E∈EPlus_sub) (hE' : E'∈EPlus_sub) (hF : F∈EPlus_sub) (hF' : F'∈EPlus_sub)
    (hEq : cFifth p (lowN p j E) (lowN p n F)-cFifth p (lowN p j' E') (lowN p n' F') ∈ V_sub p) :
    j'=j ∧ E'=E ∧ lowN p n F^2-lowN p n' F'^2 ∈ V_sub p := by
  let M := lowN p j E
  let M' := lowN p j' E'
  let N := lowN p n F
  let N' := lowN p n' F'
  let R := M^2-M'^2-(N^2-N'^2)
  have hR : HasCap 16 R := by
    unfold R
    simp only [pow_two]
    exact hasCap_sub (hasCap_sub (hasCap_mul (lowN_cap8 p j hE) (lowN_cap8 p j hE))
      (hasCap_mul (lowN_cap8 p j' hE') (lowN_cap8 p j' hE')))
      (hasCap_sub (hasCap_mul (lowN_cap8 p n hF) (lowN_cap8 p n hF))
        (hasCap_mul (lowN_cap8 p n' hF') (lowN_cap8 p n' hF')))
  have he : cFifth p M N-cFifth p M' N'=C 2*(T_drop p*(M-M'))+R := by
    unfold cFifth R; rw [map_ofNat]; ring
  have h20 := (mem_V_sub_props p hEq).1 20 (by decide)
  change (cFifth p M N-cFifth p M' N').coeff 20=0 at h20
  rw [he,Polynomial.coeff_add,Polynomial.coeff_C_mul,hR 20 (by decide),add_zero,
    show (20:ℕ)=12+8 by decide,coeff_top_mul (hasCap_T p)
      (hasCap_sub (lowN_cap8 p j hE) (lowN_cap8 p j' hE')),
    coeff_T_12,one_mul,Polynomial.coeff_sub,lowN8 p j hE,lowN8 p j' hE'] at h20
  have hj : j'=j := by linarith
  subst j'
  let R0 := lowTail p j E-lowTail p j E'-(lowTail p n F-lowTail p n' F')
  have hR0 : HasCap 12 R0 ∧ R0.coeff 11=0 :=
    cap12_zero11_sub (cap12_zero11_sub (lowTail_spec p j hE) (lowTail_spec p j hE'))
      (cap12_zero11_sub (lowTail_spec p n hF) (lowTail_spec p n' hF'))
  have heq : cFifth p (lowN p j E) (lowN p n F)-cFifth p (lowN p j E') (lowN p n' F') =
      T_drop p*(C 2*(E-E'))+C (n'^2-n^2)*H_drop p^2+R0 := by
    have hh : cFifth p (lowN p j E) (lowN p n F)-cFifth p (lowN p j E') (lowN p n' F') =
      C 2*(T_drop p*(E-E'))+(lowN p j E^2-lowN p j E'^2-(lowN p n F^2-lowN p n' F'^2)) := by
      unfold cFifth lowN; rw [map_ofNat]; ring
    rw [hh,lowN_square p j E,lowN_square p j E',lowN_square p n F,lowN_square p n' F']
    unfold R0
    simp only [map_sub]; ring
  rw [heq] at hEq
  have hlow : C 2*(E-E')∈EPlus_sub := by
    rw [←poly_smul]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hE hE')
  obtain ⟨hz,_⟩ := T_ePlus_Hsq_separate p hD hlow _ hR0.1 hR0.2 hEq
  have hEE : E'=E := (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (by simp))).symm
  subst E'
  have hh : cFifth p (lowN p j E) (lowN p n F)-cFifth p (lowN p j E) (lowN p n' F') ∈ V_sub p := by
    rw [heq]; exact hEq
  have hn := Submodule.neg_mem _ hh
  refine ⟨rfl,rfl,?_⟩
  convert hn using 1
  unfold cFifth; ring

#print axioms T_ePlus_Hsq_separate
#print axioms cFifth_mean_recovery
end
end MultiplicationBudget.DropUnion
