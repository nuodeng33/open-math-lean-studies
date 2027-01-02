import GatePoly

namespace KSReturn

variable {R S : Type} [CommRing R] [CommRing S]

def discr (X Y a : R) := X*Y*((Y+a)*(X-a))

theorem graph (q : R →+* S) (X Y a u : R) (e : q a=q (X*Y)*q u) :
    q (discr X Y a) = (q (X*Y))^2 * q ((1+X*u)*(1-Y*u)) := by
  unfold discr
  simp only [map_mul,map_add,map_one,map_sub,e]
  ring

theorem removePow (z : S) (reg : ∀ c, z*c=0 → c=0)
    (n : ℕ) (c : S) (e : z^n*c=0) : c=0 := by
  induction n with
  | zero => simpa using e
  | succ n ih =>
    rw [pow_succ',mul_assoc] at e
    exact ih (reg _ e)

theorem cancelGraph (z p j c d : S) (reg : ∀ u, z*u=0 → u=0)
    (n : ℕ) (e : (z^(n+1)*c)^2 - p*(z^2*j)*(z^n*d)^2 = 0) :
    c^2=p*j*d^2 := by
  apply sub_eq_zero.mp
  apply removePow z reg ((n+1)*2)
  rw [pow_mul]
  rw [pow_succ] at e ⊢
  linear_combination e

theorem rootCongr (q : R →+* S) (X Y a u F : R)
    (e : q a = q (X*Y)*q u) (reg : ∀ c, q (X*Y)*c=0 → c=0)
    (n : ℕ) (P Q : Co R (n+1)) (D : Co R n) (P' : R)
    (hn : form (X*Y) a (n+1) P * P' =
        (form (X*Y) a (n+1) Q)^2 - F * discr X Y a * (form (X*Y) a n D)^2)
    (h : eval u (n+1) P = 0) :
    q (eval u (n+1) Q)^2 =
      q F * q ((1+X*u)*(1-Y*u)) * q (eval u n D)^2 := by
  apply cancelGraph (q (X*Y)) _ _ _ _ reg n
  have t := congrArg q hn.symm
  rw [map_sub,map_pow,map_mul,map_mul,map_pow,map_mul,
    specialize q _ _ _ e,specialize q _ _ _ e,specialize q _ _ _ e,
    graph q X Y a u e,h,map_zero,mul_zero,zero_mul] at t
  exact t

end KSReturn