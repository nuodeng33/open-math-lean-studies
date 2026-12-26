module
public import DropUnion.CFiniteRecovery
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial
noncomputable section

def cSquare (p : PrefixParams) (j k l m : ℝ) : ℝ[X] :=
  (C j * H_drop p + C k * L0_drop p + C l * S_poly + C m * X)^2

def cRemainder (p : PrefixParams) (j k l m : ℝ) : ℝ[X] :=
  cSquare p j k l m -
    (C (j^2)*H_drop p^2+C (2*j*l)*(H_drop p*S_poly)+
      C (2*j*m)*(H_drop p*X)+C (2*j*k)*T_drop p)

lemma cRemainder_spec (p : PrefixParams) (j k l m : ℝ) :
    HasCap 8 (cRemainder p j k l m) ∧
      (cRemainder p j k l m).coeff 7 = 0 ∧
      pi8653 p (cRemainder p j k l m) = cResidual p j k l m :=
  cEdge_square_residual p j k l m

lemma cSquare_decomp (p : PrefixParams) (j k l m : ℝ) :
    cSquare p j k l m =
    C (j^2)*H_drop p^2 + C (2*j*l)*(H_drop p*S_poly) +
      C (2*j*m)*(H_drop p*X) + C (2*j*k)*T_drop p + cRemainder p j k l m := by
  unfold cRemainder
  ring

/-- Finite competing C square representatives are identical after choosing the positive H sign,
provided the two exact residual guard coordinates do not vanish. This is an actual polynomial
quotient statement, rather than an injectivity theorem on artificial coordinate vectors. -/
theorem cSquare_unique_positive (p : PrefixParams) (hD : p.D0_drop ≠ 0)
    {j k l m j' k' l' m' : ℝ} (hj : 0 < j) (hj' : 0 ≤ j')
    (hg : cGuard1 p j l ≠ 0 ∨ cGuard2 p j m ≠ 0)
    (hc : cSquare p j k l m - cSquare p j' k' l' m' ∈ V_sub p) :
    j'=j ∧ k'=k ∧ l'=l ∧ m'=m := by
  let R := cRemainder p j k l m
  let R' := cRemainder p j' k' l' m'
  have hR : HasCap 8 R := (cRemainder_spec p j k l m).1
  have hR' : HasCap 8 R' := (cRemainder_spec p j' k' l' m').1
  have hHS := hasCap_mul (hasCap_H p) hasCap_S
  have hHX : HasCap 9 (H_drop p * X) := by simpa using hasCap_mul (hasCap_H p) (hasCap_X_pow 1)
  have hHsq : (H_drop p ^ 2).coeff 16 = 1 := by
    rw [pow_two, show (16:ℕ)=8+8 by decide, coeff_top_mul (hasCap_H p) (hasCap_H p),
      coeff_H_8, mul_one]
  have hT := hasCap_T p
  have hv := mem_V_sub_props p hc
  have hj2 := hv.1 16 (by decide)
  rw [cSquare_decomp p j k l m, cSquare_decomp p j' k' l' m',
    Polynomial.coeff_sub] at hj2
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, hHsq, mul_one] at hj2
  change j^2 + 2*j*l*(H_drop p*S_poly).coeff 16 +
    2*j*m*(H_drop p*X).coeff 16 + 2*j*k*(T_drop p).coeff 16 + R.coeff 16 -
    (j'^2 + 2*j'*l'*(H_drop p*S_poly).coeff 16 +
    2*j'*m'*(H_drop p*X).coeff 16 + 2*j'*k'*(T_drop p).coeff 16 + R'.coeff 16) = 0 at hj2
  have hHX16 : (H_drop p*X).coeff 16 = 0 := hHX 16 (by decide)
  rw [hHS 16 (by decide), hHX16,
    hT 16 (by decide), hR 16 (by decide), hR' 16 (by decide)] at hj2
  have hje : j'=j := by nlinarith
  subst j'
  have hTm : T_drop p ∈ V_sub p := Submodule.subset_span ⟨5,rfl⟩
  let s := C (2*j*(k-k'))*T_drop p
  have hs : s ∈ V_sub p := by
    change C (2*j*(k-k'))*T_drop p ∈ V_sub p
    rw [← Polynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ _ hTm
  have hdiff : cSquare p j k l m - cSquare p j k' l' m' - s =
    C (2*j*(l-l'))*(H_drop p*S_poly)+C (2*j*(m-m'))*(H_drop p*X)+(R-R') := by
    rw [cSquare_decomp p j k l m,cSquare_decomp p j k' l' m']
    dsimp [s,R,R']
    simp only [map_mul,map_sub]
    ring
  have hmem : C (2*j*(l-l'))*(H_drop p*S_poly)+C (2*j*(m-m'))*(H_drop p*X)+(R-R') ∈ V_sub p := by
    rw [← hdiff]; exact Submodule.sub_mem _ hc hs
  have hV := mem_V_sub_props p hmem
  have hHX12 : (H_drop p*X).coeff 12 = 0 := hHX 12 (by decide)
  have hHX10 : (H_drop p*X).coeff 10 = 0 := hHX 10 (by decide)
  have h12 : (C (2*j*(l-l'))*(H_drop p*S_poly)+C (2*j*(m-m'))*(H_drop p*X)+(R-R')).coeff 12 = 0 := by
    simp only [Polynomial.coeff_add,Polynomial.coeff_sub,Polynomial.coeff_C_mul,
      hHS 12 (by decide),hHX12,
      hR 12 (by decide),hR' 12 (by decide),mul_zero,add_zero,sub_self]
  obtain ⟨h10,h9,_,_⟩ := hV.2.2 h12
  have hHS10 : (H_drop p*S_poly).coeff 10 = 1 := by
    rw [show (10:ℕ)=8+2 by decide, coeff_top_mul (hasCap_H p) hasCap_S,coeff_H_8]
    simp [S_poly]
  have hHX9 : (H_drop p*X).coeff 9 = 1 := by
    rw [← pow_one (X : ℝ[X])]
    rw [show (9:ℕ)=8+1 by decide,coeff_top_mul (hasCap_H p) (hasCap_X_pow 1),coeff_H_8]
    simp
  simp only [Polynomial.coeff_add,Polynomial.coeff_sub,Polynomial.coeff_C_mul,hHS10,
    hHX10,hR 10 (by decide),hR' 10 (by decide),
    mul_one,mul_zero,add_zero,sub_self] at h10
  have hle : l'=l := by nlinarith
  subst l'
  simp only [sub_self,mul_zero,map_zero,zero_mul,zero_add] at h9
  simp only [Polynomial.coeff_add,Polynomial.coeff_sub,Polynomial.coeff_C_mul,hHX9,
    hR 9 (by decide),hR' 9 (by decide),mul_one,sub_self,add_zero] at h9
  have hme : m'=m := by nlinarith
  subst m'
  have hmemR : R-R' ∈ V_sub p := by
    simpa using hmem
  have hzero12 : (R-R').coeff 12 = 0 := by rw [Polynomial.coeff_sub,hR 12 (by decide),hR' 12 (by decide),sub_self]
  have hpizero := ((mem_V_sub_props p hmemR).2.2 hzero12).2.2.2
  rw [map_sub,sub_eq_zero] at hpizero
  change pi8653 p (cRemainder p j k l m)=pi8653 p (cRemainder p j k' l m) at hpizero
  rw [(cRemainder_spec p j k l m).2.2,(cRemainder_spec p j k' l m).2.2] at hpizero
  exact ⟨rfl,(cResidual_injective p hD j l m hg hpizero).symm,rfl,rfl⟩

#print axioms cRemainder_spec
#print axioms cSquare_unique_positive
end
end MultiplicationBudget.DropUnion
