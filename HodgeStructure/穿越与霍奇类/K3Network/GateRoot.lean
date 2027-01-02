import GateNorm

namespace KSReturn

variable {R S K : Type} [CommRing R] [CommRing S] [Field K]

theorem adjust (f : R →+* K) (q : R →+* S) (c d A : R)
    (unit : ∀ x : R, f x ≠ 0 → ∃ y, x*y=1)
    (hc : f c + f d = 0) (hd : f d ≠ 0)
    (e : (q c)^2=q A * (q d)^2) :
    ∃ z : R, f z=1 ∧ (q z)^2=q A := by
  obtain ⟨y,hy⟩ := unit d hd
  refine ⟨-c*y,?_,?_⟩
  · have h : -f c = f d := by rw [neg_eq_iff_add_eq_zero,hc]
    rw [map_mul,map_neg,h,← map_mul,hy,map_one]
  · rw [map_mul,map_neg,mul_pow,neg_sq,e,mul_assoc,← mul_pow,← map_mul,hy,map_one,one_pow,mul_one]

theorem toRoot (f : R →+* K) (q : R →+* S) (X Y a u F : R)
    (unit : ∀ x : R, f x ≠ 0 → ∃ y, x*y=1)
    (e : q a = q (X*Y)*q u) (reg : ∀ c, q (X*Y)*c=0 → c=0)
    (hu : f u=0)
    (n : ℕ) (P Q : Co R (n+1)) (D : Co R n) (P' : R)
    (hn : form (X*Y) a (n+1) P * P' =
        (form (X*Y) a (n+1) Q)^2 - F * discr X Y a * (form (X*Y) a n D)^2)
    (h : eval u (n+1) P = 0)
    (hc : f (front (n+1) Q) + f (front n D) = 0)
    (hd : f (front n D) ≠ 0) :
    ∃ z : R, f z=1 ∧ (q z)^2 = q (F * ((1+X*u)*(1-Y*u))) := by
  apply adjust f q (eval u (n+1) Q) (eval u n D) _ unit
  · rwa [residual f u hu,residual f u hu]
  · rwa [residual f u hu]
  · rw [map_mul]
    exact rootCongr q X Y a u F e reg n P Q D P' hn h

end KSReturn