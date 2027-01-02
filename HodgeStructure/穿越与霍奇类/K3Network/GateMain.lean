import GateFinish

namespace KSReturn

variable {R S K : Type} [CommRing R] [CommRing S] [Field K]

theorem frontNonzero (c d eps : K) (t : ℕ) (he : eps ≠ 0) (h2 : (2:K) ≠ 0)
    (hp : c+d=0) (hm : c-d=eps*2^t) : d ≠ 0 := by
  intro hd
  rw [hd,add_zero] at hp
  rw [hp,hd,sub_self] at hm
  exact mul_ne_zero he (pow_ne_zero _ h2) hm.symm

theorem return_all (f : R →+* K) (q : R →+* S) (X Y a u F : R)
    (unit : ∀ x : R, f x ≠ 0 → ∃ y, x*y=1)
    (e : q a = q (X*Y)*q u) (reg : ∀ c, q (X*Y)*c=0 → c=0)
    (ker : ∀ x : R, q x = 0 → a-X*Y*u ∣ x)
    (hu : f u=0) (hF : f F=1) (hX : f X=0)
    (n : ℕ) (P Q : Co R (n+1)) (D : Co R n) (P' : R)
    (hn : form (X*Y) a (n+1) P * P' =
        (form (X*Y) a (n+1) Q)^2 - F * discr X Y a * (form (X*Y) a n D)^2)
    (h : eval u (n+1) P = 0)
    (eps : K) (t : ℕ) (he : eps ≠ 0) (h2 : (2:K) ≠ 0)
    (hp : f (front (n+1) Q) + f (front n D) = 0)
    (hm : f (front (n+1) Q) - f (front n D) = eps*2^t) :
    UnitTable f X Y a F := by
  have hd := frontNonzero _ _ _ t he h2 hp hm
  obtain ⟨z,hz,hq⟩ := toRoot f q X Y a u F unit e reg hu n P Q D P' hn h hp hd
  exact fromRoot f q X Y a u F z e ker hu hF hX hz hq

end KSReturn