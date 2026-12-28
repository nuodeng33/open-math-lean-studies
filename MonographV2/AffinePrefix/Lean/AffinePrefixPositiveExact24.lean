import AffinePrefixDegree24Positive
namespace StructureCompetition.PrefixFamilies
open Polynomial MF25.PrefixTwenty.Arm
open scoped Polynomial
noncomputable section
theorem affine_F_general (θ : Parameters) (H : ℝ[X]) (a q : ℝ) :
    missing (transformed θ a q) (upperArm H) =
      20*q^3+10*armZ H*q^2+4*armY H*q+armL H-
        a^2*depressedA θ*(armZ H+6*q)-a^3*depressedB θ := by
  unfold missing transformed upperArm
  simp [arm,coeff_X_pow]
  ring
theorem affine_G_general (θ : Parameters) (H : ℝ[X]) (hd : H.natDegree=12) (hm : H.Monic) (a q : ℝ) :
    missing (transformed θ a q) (lowerRemainder H) =
      10*(lowerRemainder H).coeff 5*q^2+4*(lowerRemainder H).coeff 4*q+
        (lowerRemainder H).coeff 3-a^2*depressedA θ*(lowerRemainder H).coeff 5 := by
  have zero := coeff_eq_zero_of_natDegree_lt ((lowerRemainder_cap H hd hm).trans_lt (by decide : 5<6))
  unfold missing transformed
  simp [zero]
  ring
theorem positive_discriminant_exact24 (θ : Parameters) (Y W : ℝ[X])
    (root : RootAtInfinity 12 Y W) (dim : Y.natDegree=24) (mon : Y.Monic)
    (hR : (W^2-Y).coeff 11≠0)
    (hd : 5*(depressedB θ)^2 < 8*(depressedA θ)^3) :
    ∃ a > 0, ∃ q, runs θ 2 (linearAffine a (q+a*θ.u/4) Y) := by
  let A := depressedA θ
  let B := depressedB θ
  have ha : 0<A := by
    by_contra! nh
    have he : A^3≤0 := by
      have h := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg A) nh
      nlinarith only [h]
    nlinarith only [hd,he,sq_nonneg B]
  obtain ⟨t,ht,he,hdisc⟩ := H24_positive Y W hR
  let H := H24 Y W t
  let E := lowerRemainder H
  let c := 4*E.coeff 4/E.coeff 5
  let d := E.coeff 3/E.coeff 5
  let e := 4*armY H-armZ H*c-6*d
  let f := armL H-armZ H*d
  have hD : 0 < 40*d-c^2 := by
    have hEq : (40*d-c^2) =
        (40*E.coeff 5*E.coeff 3-16*(E.coeff 4)^2)/(E.coeff 5)^2 := by
      unfold c d;field_simp
      ring
    rw [hEq]
    exact div_pos hdisc (sq_pos_of_ne_zero he)
  have gp (x : ℝ) : 0<discQuad c d x := by
    unfold discQuad
    nlinarith [sq_nonneg (20*x+c)]
  let r := B/(A*Real.sqrt A)
  have hs : Real.sqrt A≠0 := (Real.sqrt_pos.mpr ha).ne'
  have hratio2 : r^2 < 8/5 := by
    have eq : r^2=B^2/A^3 := by
      unfold r
      rw [div_pow,mul_pow,Real.sq_sqrt ha.le]
      ring
    rw [eq,div_lt_iff₀ (pow_pos ha _)]
    nlinarith only [hd]
  obtain ⟨q,hq⟩ := realRatio_range c d e f r gp hratio2
  let g := discQuad c d q
  let a := Real.sqrt (g/A)
  have hap : 0<a := Real.sqrt_pos.mpr (div_pos (gp q) ha)
  have eqA : a^2*A=g := by
    unfold a
    rw [Real.sq_sqrt (div_nonneg (gp q).le ha.le),div_mul_cancel₀ _ ha.ne']
  have sqg : Real.sqrt g=a*Real.sqrt A := by
    have hh : g=(g/A)*A := (div_mul_cancel₀ _ ha.ne').symm
    rw [hh,Real.sqrt_mul (div_nonneg (gp q).le ha.le)]
  have hN : discCubic c e f q=a^3*B := by
    change discCubic c e f q/(g*Real.sqrt g)=B/(A*Real.sqrt A) at hq
    have heq := (div_eq_div_iff (mul_ne_zero (gp q).ne' (Real.sqrt_pos.mpr (gp q)).ne') (mul_ne_zero ha.ne' hs)).mp hq
    change discCubic c e f q * (A*Real.sqrt A)=B*(g*Real.sqrt g) at heq
    rw [sqg,←eqA] at heq
    apply (mul_right_cancel₀ (mul_ne_zero ha.ne' hs))
    calc
      discCubic c e f q * (A*Real.sqrt A) = B*(a^2*A*(a*Real.sqrt A)) := by simpa [mul_assoc] using heq
      _ = a^3*B*(A*Real.sqrt A) := by ring
  obtain ⟨hm,hdeg⟩ := H24_head root t
  have hF : missing (transformed θ a q) (upperArm H)=0 := by
    rw [affine_F_general]
    change 20*q^3+10*armZ H*q^2+4*armY H*q+armL H-
      a^2*A*(armZ H+6*q)-a^3*B=0
    rw [eqA,←hN]
    unfold g discQuad discCubic e f
    ring
  have hG : missing (transformed θ a q) E=0 := by
    rw [affine_G_general θ H hdeg hm]
    change 10*E.coeff 5*q^2+4*E.coeff 4*q+E.coeff 3-a^2*A*E.coeff 5=0
    rw [eqA]
    unfold g discQuad c d
    have hE : E.coeff 5 ≠ 0 := he
    field_simp [hE]
    ring
  have hrun := realize24 root dim mon (transformed θ a q) t ht hF hG
  exact ⟨a,hap,q,runs_transformed_forward hap.ne' hrun⟩
#print axioms positive_discriminant_exact24
end
end StructureCompetition.PrefixFamilies
