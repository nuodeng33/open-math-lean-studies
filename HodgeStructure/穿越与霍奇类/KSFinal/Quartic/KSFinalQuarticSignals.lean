import KSFinalQuarticDominant

namespace KSFinal
noncomputable section
namespace Quartic

open KSFull KSFinal.Actual
variable {d : ℚ}


theorem diagonal_split (R : Subalgebra ℚ QMat) (p x y : QMat)
    (hp : p*p= -1) (hx : p*x= -(x*p)) (hy : p*y=y*p)
    (h : p ∈ R) (h1 : x+y∈R) : x∈R := by
  have hm := R.mul_mem (R.mul_mem h h1) h
  rw [mul_add,add_mul,hx,hy,neg_mul,mul_assoc x,mul_assoc y,hp,
    mul_neg,mul_neg,mul_one,mul_one,neg_neg] at hm
  have he := R.add_mem h1 hm
  rw [show x+y+(x+ -y)=(2:ℚ) • x by rw [two_smul];abel] at he
  simpa only [inv_smul_smul₀ (by norm_num : (2:ℚ) ≠ 0)] using R.smul_mem he (2:ℚ)⁻¹

theorem get_pair (R : Subalgebra ℚ QMat) (x y : QMat) (a b r : ℚ)
    (hx : x*x=r • (1:QMat)) (hy : y*y=1) (hxy : x*y=y*x)
    (hd : a^2*r-b^2 ≠ 0) (hab : a*b≠0) (hs : a • x + b • y ∈ R) :
    x∈R ∧ y∈R := by
  apply TwoPairs.recover R x y a b r hx hy hxy hd hs
  have hh := R.mul_mem hs hs
  have he : (a • x + b • y)*(a • x + b • y) =
      (a^2*r+b^2) • (1:QMat) + (2*(a*b)) • (x*y) := by
    simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,hx,hy,← hxy]
    module
  rw [he] at hh
  have h0 := (add_mem_cancel_left (R.smul_mem R.one_mem _)).mp hh
  have hne : 2*(a*b)≠0 := mul_ne_zero (by norm_num) hab
  simpa only [inv_smul_smul₀ hne] using R.smul_mem h0 (2*(a*b))⁻¹

variable (p : Parameters d)

theorem moving_odd (i : Fin 3) : P d * moving p i = -(moving p i * P d) := by
  obtain ⟨ha,hb,_,_⟩ := sample_weights d i
  have h1 : posA d * posA d = 1 := by rw [posA,eV_square,ha,one_smul]
  have h2 : posB d * posB d = 1 := by rw [posB,eV_square,hb,one_smul]
  obtain ⟨hpu,hpv,hqu,hqv,_⟩ := sample_orthogonal i
  have hX : P d*(U d i*posB d) = -(U d i*posB d*P d) := by
    rw [P,TwoPairs.common_right _ _ _ h2 (eV_anti d _ _ hqu),
      TwoPairs.common_right _ _ _ h2 (eV_anti d 2 1 (by decide)),
      neg_neg,neg_eq_iff_eq_neg]
    exact eV_anti d _ _ hpu
  have hY : P d*(posA d * V d i) = -(posA d*V d i*P d) := by
    rw [P,TwoPairs.common_left _ _ _ h1 (eV_anti d 1 2 (by decide)),
      TwoPairs.common_left _ _ _ h1 (eV_anti d _ _ hpv),neg_neg,neg_eq_iff_eq_neg]
    exact eV_anti d _ _ hqv
  rw [moving,mul_add,add_mul,mul_smul_comm,mul_smul_comm,smul_mul_assoc,
    smul_mul_assoc,hX,hY,smul_neg,smul_neg,neg_add]

theorem side_even (i j : Fin 3) (r : ℚ) :
    P d * (r • sidePart (d:=d) i j) = (r • sidePart (d:=d) i j) * P d := by
  rw [sidePart,mul_smul_comm,smul_mul_assoc,mul_add,add_mul,bracket_fixed,bracket_fixed]

end Quartic
end
end KSFinal
