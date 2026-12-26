module
public import DropUnion.AMeanRecovery
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial
open scoped Matrix
noncomputable section

lemma aQuartic_mul_H_coeff (p : PrefixParams) (a b : ℝ) :
    (monicQuartic a b * H_drop p).coeff 12=1 ∧
    (monicQuartic a b * H_drop p).coeff 10 = p.h+a := by
  have he : monicQuartic a b * H_drop p =
      X^12+C (p.h+a)*X^10+C (p.B+b)*X^9+C (a*p.h)*X^8+
      C (p.chi+a*p.B+b*p.h)*X^7+C (b*p.B)*X^6+
      C (a*p.chi)*X^5+C (b*p.chi)*X^4 := by
    unfold monicQuartic H_drop Q_poly S_poly
    simp only [map_add,map_mul]; ring
  rw [he]
  simp only [Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow]
  norm_num

/-- The multiplicative test of DROP-FLAG §4 on the true original polynomial e,
including the H coordinate and all three remaining coordinates. -/
theorem aQuartic_factor_unique (p : PrefixParams) {a b α : ℝ} {E : ℝ[X]}
    (h_om : p.h+a-p.d0 ≠ 0) (hDab : p.D_guard a b ≠ 0) (hE : E ∈ EPlus_sub)
    (hmem : monicQuartic a b * (C α*H_drop p+E) ∈ V_sub p) :
    α=0 ∧ E=0 := by
  obtain ⟨cQ,cS,cX,rfl⟩ := (mem_EPlus_iff E).mp hE
  let e := monicQuartic a b
  let R := eplusPoly cQ cS cX
  have heR : HasCap 8 (e*R) := hasCap_mul (hasCap_monicQuartic a b) (hasCap_eplus cQ cS cX)
  have hT : T_drop p ∈ V_sub p := Submodule.subset_span ⟨5,rfl⟩
  have hαT : C α * T_drop p ∈ V_sub p := by
    rw [← poly_smul]; exact Submodule.smul_mem _ _ hT
  have heq : e*(C α*H_drop p+R)-C α*T_drop p =
      C α*(e*H_drop p)+e*R-C α*T_drop p := by ring
  have hv := Submodule.sub_mem _ hmem hαT
  change e*(C α*H_drop p+R)-C α*T_drop p ∈ V_sub p at hv
  rw [heq] at hv
  have htest := mem_V_sub_props p hv
  have h12 : (C α*(e*H_drop p)+e*R-C α*T_drop p).coeff 12=0 := by
    simp only [Polynomial.coeff_add,Polynomial.coeff_sub,Polynomial.coeff_C_mul,heR 12 (by decide),
      coeff_T_12,show (e*H_drop p).coeff 12=1 from (aQuartic_mul_H_coeff p a b).1]
    ring
  have h10 := (htest.2.2 h12).1
  have he10 : (e*H_drop p).coeff 10=p.h+a := (aQuartic_mul_H_coeff p a b).2
  have hT10 : (T_drop p).coeff 10=p.d0 := by simp [T_drop,Polynomial.coeff_X_pow]
  simp only [Polynomial.coeff_add,Polynomial.coeff_sub,Polynomial.coeff_C_mul,heR 10 (by decide),
    he10,hT10,add_zero] at h10
  have hα : α=0 := by
    apply (mul_eq_zero.mp (show α*(p.h+a-p.d0)=0 by linarith [h10])).resolve_right h_om
  subst α
  have hRmem : e*R ∈ V_sub p := by simpa using hmem
  have hpi := ((mem_V_sub_props p hRmem).2.2 (heR 12 (by decide))).2.2.2
  change pi8653 p (monicQuartic a b * eplusPoly cQ cS cX)=0 at hpi
  rw [pi8653_mul_eplus] at hpi
  have hu : IsUnit (J_mat p a b).det := isUnit_iff_ne_zero.mpr (by rw [det_J_mat]; exact neg_ne_zero.mpr hDab)
  have hk := congrArg (fun v : Fin 3 → ℝ => (J_mat p a b)⁻¹ *ᵥ v) hpi
  rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hu,Matrix.one_mulVec,Matrix.mulVec_zero] at hk
  have hQ : cQ=0 := congrFun hk 0
  have hS : cS=0 := congrFun hk 1
  have hX : cX=0 := congrFun hk 2
  subst cQ;subst cS;subst cX
  exact ⟨rfl,by simp [eplusPoly]⟩

#print axioms aQuartic_factor_unique
end
end MultiplicationBudget.DropUnion
