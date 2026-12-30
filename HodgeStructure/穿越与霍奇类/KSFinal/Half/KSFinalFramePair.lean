import KSFinalTwoPairs

namespace KSFinal
noncomputable section
namespace TwoPairs

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

theorem common_left (a b c : A) (ha : a*a=1) (hab : a*b= -(b*a)) :
    (a*b)*(a*c) = -(b*c) := by
  rw [← mul_assoc,mul_assoc a b,← show -(a*b) = b*a by rw [hab,neg_neg],
    mul_neg,neg_mul,← mul_assoc,ha,one_mul]

theorem common_right (a b c : A) (hb : b*b=1) (hbc : b*c= -(c*b)) :
    (a*b)*(c*b) = -(a*c) := by
  rw [← mul_assoc,mul_assoc a b,hbc,mul_neg,neg_mul,mul_assoc,mul_assoc,hb,mul_one]

theorem disjoint (a b c d : A) (hac : a*c= -(c*a)) (had : a*d= -(d*a))
    (hbc : b*c= -(c*b)) (hbd : b*d= -(d*b)) :
    (a*b)*(c*d) = (c*d)*(a*b) := by
  have h (x : A) (hxc : x*c= -(c*x)) (hxd : x*d= -(d*x)) :
      x*(c*d)=(c*d)*x := by
    rw [← mul_assoc,hxc,neg_mul,mul_assoc,hxd,mul_neg,neg_neg,mul_assoc]
  rw [mul_assoc,h b hbc hbd,← mul_assoc,h a hac had,mul_assoc]

theorem two_frames [CharZero K] (R : Subalgebra K A)
    (p q u v : A) (a b c e r : K)
    (hp : p*p=1) (hq : q*q=1) (hu : u*u=(-r) • (1:A)) (hv : v*v= -1)
    (hpq : p*q = -(q*p)) (hpu : p*u= -(u*p)) (hpv : p*v= -(v*p))
    (hqu : q*u= -(u*q)) (hqv : q*v= -(v*q)) (huv : u*v= -(v*u))
    (hb : b ≠ 0) (he : e ≠ 0) (ha : a*a-r*b*b=1) (hc : c*c-e*e=1)
    (hne : a^2 ≠ c^2) (hp₀ : p*q∈R)
    (hz : (a • p + b • u)*(c • q + e • v) ∈ R) :
    u*q ∈ R ∧ p*v ∈ R := by
  have hqp : q*p= -(p*q) := by rw [hpq,neg_neg]
  have hup : u*p= -(p*u) := by rw [hpu,neg_neg]
  have hP : (p*q)*(p*q) = -1 := by rw [common_left _ _ _ hp hpq,hq]
  have hX : (u*q)*(u*q) = r • (1:A) := by
    rw [common_right _ _ _ hq hqu,hu,neg_smul,neg_neg]
  have hY : (p*v)*(p*v)=1 := by rw [common_left _ _ _ hp hpv,hv,neg_neg]
  have hPX : (p*q)*(u*q) = -((u*q)*(p*q)) := by
    rw [common_right _ _ _ hq hqu,common_right _ _ _ hq hqp,hpu,neg_neg]
  have hPY : (p*q)*(p*v) = -((p*v)*(p*q)) := by
    rw [common_left _ _ _ hp hpq,common_left _ _ _ hp hpv,hqv,neg_neg]
  have hPV : (p*q)*((u*q)*(p*v)) = u*v := by
    rw [← mul_assoc,common_right _ _ _ hq hqu,neg_mul,common_left _ _ _ hp hpu,neg_neg]
  apply resolve R (p*q) (u*q) (p*v) a b c e r hP hX hY hPX hPY
    (disjoint _ _ _ _ hup huv hqp hqv) hb he ha hc hne hp₀
  rw [hPV]
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm] at hz
  convert hz using 1
  module

end TwoPairs
end
end KSFinal
