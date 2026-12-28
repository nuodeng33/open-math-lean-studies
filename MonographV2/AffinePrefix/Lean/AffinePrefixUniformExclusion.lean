import AffinePrefixUniformGate
import AffinePrefixPositiveExact24
import AffinePrefixDegree24Necessity
namespace StructureCompetition.PrefixFamilies
open Polynomial MF25.PrefixTwenty.Arm
open scoped Polynomial
noncomputable section
theorem gate_exclusion_uniform :
    ∃ ε>0, ∀ (H : ℝ[X]), H.natDegree=12 → H.Monic → 0<armZ H →
    (∀ i : ℕ, 3 ≤ i → i ≤ 10 → abs (normRows H i) < ε) →
    ∀ (θ : Parameters) (a q : ℝ),
      missing (transformed θ a q) (upperArm H)=0 →
      missing (transformed θ a q) (lowerRemainder H)=0 →
      (armZ H)^2 /4 < a^2*depressedA θ ∧
      0 < a^6*(8*(depressedA θ)^3-5*(depressedB θ)^2) := by
  obtain ⟨ε,hε,hunif⟩ := norm_gate_uniform
  refine ⟨ε,hε,?_⟩
  intro H hd hm hz hs θ a q hF hG
  let v : NR := fun i=>normRows H (i.val+3)
  have hv (i : Fin 8) : |v i|<ε := hs _ (by omega) (by omega)
  obtain ⟨h5,hdisc,hpositive⟩ := hunif v hv
  have hav (i : ℕ) (hi : 3 ≤ i) (hj : i ≤ 10) : fromNR v i=normRows H i := by
    unfold fromNR
    split
    · change normRows H (i-3+3)=_
      rw [Nat.sub_add_cancel hi]
    · omega
  have hY : normY (fromNR v)=normY (normRows H) := by
    unfold normY;rw [hav 10 (by decide) (by decide)]
  have hL : normL (fromNR v)=normL (normRows H) := by
    unfold normL;rw [hY,hav 9 (by decide) (by decide)]
  have hB : normB (fromNR v)=normB (normRows H) := by
    unfold normB;rw [hY,hL,hav 8 (by decide) (by decide)]
  have hC : normC (fromNR v)=normC (normRows H) := by
    unfold normC;rw [hY,hL,hB,hav 7 (by decide) (by decide)]
  have hJ : normJ6 (fromNR v)=normJ6 (normRows H) := by
    unfold normJ6;rw [hY,hL,hB,hC,hav 6 (by decide) (by decide)]
  have hE5 : normE5 (fromNR v)=normE5 (normRows H) := by
    unfold normE5;rw [hY,hL,hB,hC,hJ,hav 5 (by decide) (by decide)]
  have hE4 : normE4 (fromNR v)=normE4 (normRows H) := by
    unfold normE4;rw [hY,hL,hB,hC,hJ,hav 4 (by decide) (by decide)]
  have hE3 : normE3 (fromNR v)=normE3 (normRows H) := by
    unfold normE3;rw [hL,hB,hC,hJ,hav 3 (by decide) (by decide)]
  let z := armZ H
  let E := lowerRemainder H
  have hz0 : z≠0 := hz.ne'
  rw [hE5,←normalize_E5 H hz0] at h5
  have e5pos : 0<E.coeff 5 := by
    exact (div_pos_iff.mp h5).resolve_right (fun h => (not_lt_of_ge (pow_nonneg hz.le 7)) h.2) |>.1
  have e5ne : E.coeff 5≠0 := e5pos.ne'
  have Qc : qc v=4*E.coeff 4/(E.coeff 5*z) := by
    unfold qc
    rw [hE4,hE5,←normalize_E4 H hz0,←normalize_E5 H hz0]
    change 4*(E.coeff 4/z^8)/(E.coeff 5/z^7)=_
    field_simp [hz0,e5ne]
  have Qd : qd v=E.coeff 3/(E.coeff 5*z^2) := by
    unfold qd
    rw [hE3,hE5,←normalize_E3 H hz0,←normalize_E5 H hz0]
    change (E.coeff 3/z^9)/(E.coeff 5/z^7)=_
    field_simp [hz0,e5ne]
  have Ce : ce v=4*armY H/z^2-qc v-6*qd v := by
    unfold ce;rw [hY,←normalize_Y H hz0];ring
  have Cf : cf v=armL H/z^3-qd v := by
    unfold cf;rw [hL,←normalize_L H hz0]
  rw [affine_G_general θ H hd hm] at hG
  rw [affine_F_general] at hF
  have gEq : a^2*depressedA θ=z^2*discQuad (qc v) (qd v) (q/z) := by
    unfold discQuad
    rw [Qc,Qd]
    change 10*E.coeff 5*q^2+4*E.coeff 4*q+E.coeff 3-a^2*depressedA θ*E.coeff 5=0 at hG
    field_simp [hz0,e5ne]
    linear_combination -hG
  have nEq : a^3*depressedB θ=z^3*discCubic (qc v) (ce v) (cf v) (q/z) := by
    rw [gEq] at hF
    unfold discCubic discQuad at *
    rw [Ce,Cf]
    change 20*q^3+10*z*q^2+4*armY H*q+armL H-z^2*(10*(q/z)^2+qc v*(q/z)+qd v)*(z+6*q)-a^3*depressedB θ=0 at hF
    field_simp [hz0] at hF ⊢
    linear_combination -hF
  have hq : 1/4<discQuad (qc v) (qd v) (q/z) := by
    unfold discQuad
    nlinarith only [hdisc,sq_nonneg (20*(q/z)+qc v)]
  constructor
  · rw [gEq]
    nlinarith only [mul_lt_mul_of_pos_left hq (sq_pos_of_ne_zero hz0)]
  · have hp := mul_pos (pow_pos hz 6) (hpositive (q/z))
    rw [show a^6*(8*(depressedA θ)^3-5*(depressedB θ)^2) =
      8*(a^2*depressedA θ)^3-5*(a^3*depressedB θ)^2 by ring,gEq,nEq]
    convert hp using 1; ring
#print axioms gate_exclusion_uniform
end
end StructureCompetition.PrefixFamilies
