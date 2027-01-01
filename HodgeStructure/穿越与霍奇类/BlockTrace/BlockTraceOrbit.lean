import BlockTraceCompare

namespace BlockTrace

variable {R : Type*} [CommRing R] {w S c d N : R} {b : ℕ}

theorem last_reduction (hw : w^(4*b)=0)
    (hc : (2+w*S)^b=(1+w*S)*c+(w*S)^b*d) :
    w^(2*b)*(phase (w*S)^b-power 2 b w S*c)
     = w^(3*b)*((1+w*S)*c)*(S^b-1) := by
  rw [power,show (2-2)*b+1 = 1 by simp,pow_one,phase,mul_pow,hc,mul_pow]
  rw [Nat.mul_comm 4 b,pow_mul] at hw
  rw [Nat.mul_comm 2 b,Nat.mul_comm 3 b,pow_mul,pow_mul]
  calc
    _ = (w^b)^3*((1+w*S)*c)*(S^b-1) + (w^b)^4*(S^b)^2*d := by ring
    _ = _ := by rw [hw,zero_mul,zero_mul,add_zero]

theorem correction_unit (hw : Small w) (hb : 1≤b) (h₂ : IsUnit (2:R))
    (hc : (2+w*S)^b=(1+w*S)*c+(w*S)^b*d) :
    IsUnit ((1+w*S)*c) := by
  rw [eq_sub_of_add_eq (Eq.symm hc)]
  have e : w ∣ (w*S)^b*d :=
    dvd_mul_of_dvd_left ((dvd_mul_right w S).trans (dvd_pow_self _ (by omega))) _
  obtain ⟨v,hv⟩ := e
  rw [hv,sub_eq_add_neg,← mul_neg]
  exact add_later hw ((add_later hw h₂ S).pow b) _

theorem echo (hn : IsNilpotent N) (w : R) (hu : IsUnit (b:R)) :
    ∃ d, IsUnit d ∧ (1+w^(b-2)*N)^b-1=w^(b-2)*N*d := by
  obtain ⟨d,hd⟩ := binomial2 (w^(b-2)*N) b
  refine ⟨_,?_,by rw [hd,add_sub_cancel_left]⟩
  rw [mul_comm _ N,mul_assoc]
  exact add_later (nil_small hn) hu _

end BlockTrace
