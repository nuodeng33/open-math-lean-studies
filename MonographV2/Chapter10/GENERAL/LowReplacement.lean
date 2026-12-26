import LowSections
namespace MF01.General
open Polynomial
open MF01.FourBoundary
noncomputable section

theorem space2_of_support {u d:ℕ→ℕ→ℝ} {W:P}
    (h:∀ r : ℕ, r ≠ 0 → r ≠ 1 → r ≠ 2 → r ≠ 4 → W.coeff r=0) :
    W∈canonicalSpace u d 2 := by
  refine ⟨W.coeff 0,![W.coeff 1,W.coeff 2,W.coeff 4],?_⟩
  rw [Fin.sum_univ_three]
  ext r
  by_cases h0:r=0
  · subst r; simp [canonicalFlag,coeff_X_pow]
  by_cases h1:r=1
  · subst r; simp [canonicalFlag,coeff_C_mul,coeff_X_pow]
  by_cases h2:r=2
  · subst r; simp [canonicalFlag,coeff_C_mul,coeff_X_pow]
  by_cases h4:r=4
  · subst r; simp [canonicalFlag,coeff_C_mul,coeff_X_pow]
  rw [h r h0 h1 h2 h4]
  simp [canonicalFlag,coeff_C,coeff_C_mul,coeff_X_pow,coeff_X,h0,h1,h2,h4]

def altD3 (s t:ℝ) : P := C s*X^2+C t*X

theorem altD3_delta (u d:ℕ→ℕ→ℝ) (s t:ℝ) (h:-2*s*t=-2*lowS d*lowT d) :
    (altD3 s t)^2-(gateD u d 0)^2∈canonicalSpace u d 2 := by
  rw [gate3_D]
  refine ⟨0,![0,t^2-(lowT d)^2,s^2-(lowS d)^2],?_⟩
  rw [Fin.sum_univ_three]
  simp [canonicalFlag,altD3]
  have he : s*t=lowS d*lowT d := by linarith
  have hC : C s*C t=C (lowS d)*C (lowT d) := by rw [← map_mul,← map_mul,he]
  calc
    _ = (C s^2-C (lowS d)^2)*X^4+(C t^2-C (lowT d)^2)*X^2+
        2*(C s*C t-C (lowS d)*C (lowT d))*X^3 := by ring
    _ = _ := by rw [hC]; ring

def altD4 (A B e a b:ℝ) : P := C e*X^4+C (a+e*A/2)*X^2+C (b+e*B/2)*X

theorem altD4_square (A B e a b:ℝ) :
    (altD4 A B e a b)^2=C (e^2)*X^8+C (2*e*(a+e*A/2))*X^6+
      C (2*e*(b+e*B/2))*X^5+C ((a+e*A/2)^2)*X^4+
      C (2*(a+e*A/2)*(b+e*B/2))*X^3+C ((b+e*B/2)^2)*X^2 := by
  unfold altD4
  simp only [map_mul,map_pow,C_ofNat]
  ring

theorem altD4_remainder (u d:ℕ→ℕ→ℝ) (m:ℕ) (F:P) (hf:topPlus u d m F) (hm:4≤m)
    (s t e a b:ℝ) (hchart:chart (s,t,e,a,b)=lowData F m) :
    let F3:=recoverAt m F 3
    let R4:=recoverAt m F 4-F3^2
    let D:=altD4 (F3.coeff 6) (F3.coeff 5) e a b
    R4+D^2∈canonicalSpace u d 3 := by
  dsimp only
  let F3:=recoverAt m F 3
  let R4:=recoverAt m F 4-F3^2
  let A:=F3.coeff 6
  let B:=F3.coeff 5
  let α:=lowAlpha F m
  let D:=altD4 A B e a b
  let W:=R4+D^2-C (e^2)*F3
  have hv : R4.coeff 6= -2*e*a := (congrArg (fun q:Four=>q.2.1) hchart).symm
  have hw : R4.coeff 5= -2*e*b := (congrArg (fun q:Four=>q.2.2.1) hchart).symm
  have ha : α=-2*s*t := (congrArg (fun q:Four=>q.1) hchart).symm
  have hz : R4.coeff 3-(A*R4.coeff 5+B*R4.coeff 6)/2=α*e^2-2*a*b := by
    rw [ha]
    exact (congrArg (fun q:Four=>q.2.2.2) hchart).symm
  have hF3 : F3.natDegree=8 ∧ F3.Monic := by
    rw [show F3=squareRootRec (recoverAt m F 4) 8 from recoverAt_adjacent m 4 (by decide) hm F]
    exact squareRootRec_degree_monic _ _
  have hF3top : F3.coeff 8=1 := hF3.1 ▸ hF3.2.coeff_natDegree
  have hRcap : R4.natDegree<8 := (recovered_remainder u d m F hf 4 (by decide) hm).1
  have hR8 : R4.coeff 8=0 := coeff_eq_zero_of_natDegree_lt hRcap
  have hR7 : R4.coeff 7=0 := (gate4_coefficients u d m F hf hm).1
  have hF7 : F3.coeff 7=0 := (gate3_coefficients u d m F hf (by omega)).1
  have hDcap : D.natDegree≤4 := by
    unfold D altD4
    apply (natDegree_add_le _ _).trans
    refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_
    all_goals exact natDegree_mul_le.trans (by simp)
  have hDsq : (D^2).natDegree≤8 := by rw [natDegree_pow]; omega
  have hFcap : (C (e^2)*F3).natDegree≤8 := natDegree_mul_le.trans (by rw [natDegree_C,hF3.1])
  have hWcap : W.natDegree≤8 :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le hRcap.le hDsq)) hFcap)
  have hDcoeff (r:ℕ) : (D^2).coeff r =
    (if r=8 then e^2 else 0)+(if r=6 then 2*e*(a+e*A/2) else 0)+
    (if r=5 then 2*e*(b+e*B/2) else 0)+(if r=4 then (a+e*A/2)^2 else 0)+
    (if r=3 then 2*(a+e*A/2)*(b+e*B/2) else 0)+(if r=2 then (b+e*B/2)^2 else 0) := by
    unfold D
    rw [altD4_square]
    simp only [coeff_add,coeff_C_mul,coeff_X_pow]
    split_ifs <;> ring
  have W3 : W.coeff 3=0 := by
    unfold W
    rw [coeff_sub,coeff_add,coeff_C_mul,hDcoeff]
    norm_num
    have hα : F3.coeff 3=A*B/2+α := by unfold α lowAlpha A B F3; ring
    rw [hα]
    rw [hv,hw] at hz
    nlinarith [hz]
  have W5 : W.coeff 5=0 := by
    unfold W
    rw [coeff_sub,coeff_add,coeff_C_mul,hDcoeff,hw]
    norm_num
    dsimp [B]
    ring
  have W6 : W.coeff 6=0 := by
    unfold W
    rw [coeff_sub,coeff_add,coeff_C_mul,hDcoeff,hv]
    norm_num
    dsimp [A]
    ring
  have W7 : W.coeff 7=0 := by
    unfold W
    rw [coeff_sub,coeff_add,coeff_C_mul,hDcoeff,hR7,hF7]
    norm_num
  have W8 : W.coeff 8=0 := by
    unfold W
    rw [coeff_sub,coeff_add,coeff_C_mul,hDcoeff,hR8,hF3top]
    norm_num
  have hW : W∈canonicalSpace u d 2 := by
    apply space2_of_support
    intro r h0 h1 h2 h4
    by_cases hr:r≤8
    · interval_cases r <;> simp_all
    · exact coeff_eq_zero_of_natDegree_lt (hWcap.trans_lt (by omega))
  have hF3mem : F3∈canonicalSpace u d 3 := by
    have ht := recovered_topPlus u d m F hf 3 (by decide) (by omega)
    rw [show F3=canonicalFlag u d 3+(F3-canonicalFlag u d 3) by ring]
    exact canonicalSpace_add canonicalSpace_top (canonicalSpace_mono ht)
  change R4+D^2∈_
  have he:R4+D^2=W+C (e^2)*F3 := by unfold W; ring
  rw [he]
  exact canonicalSpace_add (canonicalSpace_mono hW) (canonicalSpace_smul hF3mem _)

#print axioms altD3_delta
#print axioms altD4_remainder
end
end MF01.General
