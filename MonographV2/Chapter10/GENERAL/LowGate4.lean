import LowGate3
namespace MF01.General
open Polynomial
noncomputable section

def fourthE (d:ℕ→ℕ→ℝ) : ℝ := d 4 2
def fourthF (u d:ℕ→ℕ→ℝ) : ℝ := d 4 1-fourthE d*lowA u/2
def fourthG (u d:ℕ→ℕ→ℝ) : ℝ := d 4 0-fourthE d*lowB u/2

theorem gate4_D (u d:ℕ→ℕ→ℝ) :
    gateD u d 1=C (fourthE d)*X^4+C (d 4 1)*X^2+C (d 4 0)*X := by
  unfold gateD fourthE
  rw [Fin.sum_univ_three]
  simp [canonicalFlag]
  ring

theorem gate4_D_square (u d:ℕ→ℕ→ℝ) :
    (gateD u d 1)^2 = C ((fourthE d)^2)*X^8+
      C (2*fourthE d*d 4 1)*X^6+C (2*fourthE d*d 4 0)*X^5+
      C ((d 4 1)^2)*X^4+C (2*d 4 1*d 4 0)*X^3+C ((d 4 0)^2)*X^2 := by
  rw [gate4_D]
  simp only [map_mul,map_pow,C_ofNat]
  ring

theorem gate4_remainder (u d:ℕ→ℕ→ℝ) (m:ℕ) (F:P) (hf:topPlus u d m F) (hm:4≤m) :
    let F3:=recoverAt m F 3
    let R4:=recoverAt m F 4-F3^2
    R4+(gateD u d 1)^2-C ((fourthE d)^2)*F3∈canonicalSpace u d 2 := by
  dsimp only
  let F3:=recoverAt m F 3
  let R4:=recoverAt m F 4-F3^2
  let D4:=gateD u d 1
  have hR : R4+D4^2∈canonicalSpace u d 3 := by
    have H := (recovered_remainder u d m F hf 4 (by decide) hm).2
    exact H
  have hRdeg : R4.natDegree<8 := (recovered_remainder u d m F hf 4 (by decide) hm).1
  have htop := recovered_topPlus u d m F hf 3 (by decide) (by omega)
  have hF3 : F3∈canonicalSpace u d 3 := by
    rw [show F3=canonicalFlag u d 3+(F3-canonicalFlag u d 3) by ring]
    exact canonicalSpace_add canonicalSpace_top (canonicalSpace_mono htop)
  have hS := canonicalSpace_sub hR (canonicalSpace_smul hF3 ((fourthE d)^2))
  have hSdeg : (R4+D4^2-C ((fourthE d)^2)*F3).natDegree≤8 := canonicalSpace_degree hS
  have hAdj : F3=squareRootRec (recoverAt m F 4) 8 := recoverAt_adjacent m 4 (by decide) hm F
  have hmonic : F3.natDegree=8 ∧ F3.Monic := by rw [hAdj]; exact squareRootRec_degree_monic _ _
  have hF3top : F3.coeff 8=1 := hmonic.1 ▸ hmonic.2.coeff_natDegree
  have hR0 : R4.coeff 8=0 := coeff_eq_zero_of_natDegree_lt hRdeg
  have hD4 : (D4^2).coeff 8=(fourthE d)^2 := by
    unfold D4
    rw [gate4_D_square]
    simp only [coeff_add,coeff_C_mul,coeff_X_pow]
    norm_num
  have hS0 : (R4+D4^2-C ((fourthE d)^2)*F3).coeff 8=0 := by
    rw [coeff_sub,coeff_add,coeff_C_mul,hR0,hD4,hF3top]
    ring
  exact canonicalSpace_drop hS (degree_lt_of_top_zero (by decide : 0<8) hSdeg hS0)

/-- Original v,w,z formulas, valid for every lift, including e₄=0. -/
theorem gate4_coefficients (u d:ℕ→ℕ→ℝ) (m:ℕ) (F:P) (hf:topPlus u d m F) (hm:4≤m) :
    let F3:=recoverAt m F 3
    let R4:=recoverAt m F 4-F3^2
    let v:=R4.coeff 6
    let w:=R4.coeff 5
    let z:=R4.coeff 3-(lowA u*w+lowB u*v)/2
    let α:=-2*lowS d*lowT d
    R4.coeff 7=0 ∧ v= -2*fourthE d*fourthF u d ∧ w= -2*fourthE d*fourthG u d ∧
      z= α*(fourthE d)^2-2*fourthF u d*fourthG u d := by
  dsimp only
  let F3:=recoverAt m F 3
  let R4:=recoverAt m F 4-F3^2
  let D:=gateD u d 1
  let e:=fourthE d
  have H := gate4_remainder u d m F hf hm
  have h (r:ℕ) (h0:r≠0) (h1:r≠1) (h2:r≠2) (h4:r≠4) :
      R4.coeff r=e^2*F3.coeff r-(D^2).coeff r := by
    have he := space2_coeff_zero H h0 h1 h2 h4
    change (R4+D^2-C (e^2)*F3).coeff r=0 at he
    rw [coeff_sub,coeff_add,coeff_C_mul] at he
    linarith
  obtain ⟨h7,h6,h5,h3⟩ := gate3_coefficients u d m F hf (by omega)
  have D7 : (D^2).coeff 7=0 := by
    unfold D; rw [gate4_D_square]; simp only [coeff_add,coeff_C_mul,coeff_X_pow]; norm_num
  have D6 : (D^2).coeff 6=2*e*d 4 1 := by
    unfold D; rw [gate4_D_square]; simp only [coeff_add,coeff_C_mul,coeff_X_pow]; norm_num [e]
  have D5 : (D^2).coeff 5=2*e*d 4 0 := by
    unfold D; rw [gate4_D_square]; simp only [coeff_add,coeff_C_mul,coeff_X_pow]; norm_num [e]
  have D3 : (D^2).coeff 3=2*d 4 1*d 4 0 := by
    unfold D; rw [gate4_D_square]; simp only [coeff_add,coeff_C_mul,coeff_X_pow]; norm_num
  change R4.coeff 7=0 ∧ _ ∧ _ ∧ _
  rw [h 7 (by decide) (by decide) (by decide) (by decide),
    h 6 (by decide) (by decide) (by decide) (by decide),
    h 5 (by decide) (by decide) (by decide) (by decide),
    h 3 (by decide) (by decide) (by decide) (by decide),D7,D6,D5,D3,h7,h6,h5,h3]
  refine ⟨by ring,?_,?_,?_⟩
  all_goals dsimp [e,fourthF,fourthG]; ring

theorem gate4_quad_identity (u d:ℕ→ℕ→ℝ) (m:ℕ) (F:P) (hf:topPlus u d m F) (hm:4≤m) :
    let F3:=recoverAt m F 3
    let R4:=recoverAt m F 4-F3^2
    let v:=R4.coeff 6
    let w:=R4.coeff 5
    let z:=R4.coeff 3-(F3.coeff 6*w+F3.coeff 5*v)/2
    let α:=F3.coeff 3-F3.coeff 6*F3.coeff 5/2
    let y:=(fourthE d)^2
    α*y^2-z*y-v*w/2=0 ∧ z^2+2*α*v*w=(α*y+2*fourthF u d*fourthG u d)^2 := by
  obtain ⟨_,h6,h5,_⟩ := gate3_coefficients u d m F hf (by omega)
  obtain ⟨_,hv,hw,hz⟩ := gate4_coefficients u d m F hf hm
  have ha := gate3_alpha u d m F hf (by omega)
  dsimp only at hv hw hz ha ⊢
  rw [ha,h6,h5,hz,hv,hw]
  constructor <;> ring

#print axioms gate4_remainder
#print axioms gate4_coefficients
#print axioms gate4_quad_identity
end
end MF01.General
