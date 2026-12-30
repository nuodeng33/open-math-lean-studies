import KSFinalReadCost

namespace KSFinal
noncomputable section
namespace TwoPairs

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- Two commuting product axes are recovered by a two by two linear system. -/
theorem recover (R : Subalgebra K A) (x y : A) (a b r : K)
    (hx : x*x=r • (1:A)) (hy : y*y=1) (hxy : x*y=y*x)
    (hd : a^2*r-b^2 ≠ 0) (hs : a • x + b • y ∈ R) (hm : x*y∈R) :
    x∈R ∧ y∈R := by
  let u := a • x + b • y
  have hv : u * (x*y) = b • x + (a*r) • y := by
    unfold u
    rw [add_mul,smul_mul_assoc,smul_mul_assoc,← mul_assoc x x,hx,smul_mul_assoc,one_mul,
       ← mul_assoc y x,← hxy,mul_assoc x y,hy,mul_one,smul_smul,add_comm]
  have hf : b • x + (a*r) • y ∈ R := hv ▸ (R.mul_mem hs hm : u*(x*y)∈R)
  have h1 : (a^2*r-b^2) • x ∈ R := by
    rw [show (a^2*r-b^2) • x = (a*r) • (a • x+b • y) - b • (b • x+(a*r) • y) by module]
    exact R.sub_mem (R.smul_mem hs _) (R.smul_mem hf _)
  have h2 : (a^2*r-b^2) • y ∈ R := by
    rw [show (a^2*r-b^2) • y = a • (b • x+(a*r) • y)-b • (a • x+b • y) by module]
    exact R.sub_mem (R.smul_mem hf _) (R.smul_mem hs _)
  exact ⟨(inv_smul_smul₀ hd x ▸ R.smul_mem h1 (a^2*r-b^2)⁻¹),
    (inv_smul_smul₀ hd y ▸ R.smul_mem h2 (a^2*r-b^2)⁻¹)⟩

theorem resolve [CharZero K] (R : Subalgebra K A) (p x y : A) (a b c e r : K)
    (hp : p*p= -1) (hx : x*x=r • (1:A)) (hy : y*y=1)
    (hpx : p*x= -(x*p)) (hpy : p*y= -(y*p)) (hxy : x*y=y*x)
    (hb : b ≠ 0) (he : e ≠ 0) (ha : a*a-r*b*b=1) (hc : c*c-e*e=1)
    (hne : a^2 ≠ c^2) (hp₀ : p∈R)
    (hq : (a*c) • p + ((b*c) • x + (a*e) • y) + (b*e) • (p*(x*y)) ∈ R) :
    x∈R ∧ y∈R := by
  let u := (b*c) • x + (a*e) • y
  let v := (b*e) • (p*(x*y))
  have h : u+v ∈ R := by
    rw [add_assoc] at hq
    exact (add_mem_cancel_left (R.smul_mem hp₀ (a*c))).mp hq
  have hu : p * u * p = u := by
    have aux (t : A) (ht : p*t= -(t*p)) : p*t*p=t := by
      rw [ht,neg_mul,mul_assoc,hp,mul_neg,mul_one,neg_neg]
    unfold u
    rw [mul_add,mul_smul_comm,mul_smul_comm,add_mul,smul_mul_assoc,smul_mul_assoc,
      aux x hpx,aux y hpy]
  have hv : p*v*p = -v := by
    have hcomm : p*(x*y) = x*y*p := by
      rw [← mul_assoc,hpx,neg_mul,mul_assoc,hpy,mul_neg,neg_neg,mul_assoc]
    unfold v
    rw [mul_smul_comm,smul_mul_assoc,← mul_assoc p p,hp,neg_mul,one_mul,neg_mul,
      ← hcomm,smul_neg]
  have hh := R.mul_mem (R.mul_mem hp₀ h) hp₀
  rw [mul_add,add_mul,hu,hv] at hh
  have hs : u∈R := by
    have h2 := R.add_mem h hh
    rw [show (u+v)+(u+ -v)=(2:K) • u by rw [two_smul];abel] at h2
    simpa only [inv_smul_smul₀ (by norm_num : (2:K) ≠ 0)] using R.smul_mem h2 (2:K)⁻¹
  have hv' : v∈R := (add_mem_cancel_left hs).mp h
  have hz : x*y ∈ R := by
    have h3 := R.mul_mem hp₀ (R.smul_mem hv' (b*e)⁻¹)
    unfold v at h3
    rw [inv_smul_smul₀ (mul_ne_zero hb he),← mul_assoc,hp,neg_mul,one_mul] at h3
    simpa only [neg_neg] using R.neg_mem h3
  have hd : (b*c)^2*r - (a*e)^2 ≠ 0 := by
    rw [show (b*c)^2*r - (a*e)^2 = a^2-c^2 by linear_combination -(c^2)*ha + a^2*hc]
    exact sub_ne_zero.mpr hne
  exact recover R x y _ _ r hx hy hxy hd hs hz

end TwoPairs
end
end KSFinal
