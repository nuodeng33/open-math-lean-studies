import PivotFive

namespace Pivot
variable {R k : Type*} [CommRing R] [CommRing k] {π : R →+* k}
variable {P : Supply R} {m l t : R}

theorem fives {q x y : R} (g : (5:R) ≠ 0) (d : m=5*l)
    [IsDomain R] (w : P.hit x y l 0) (s : pure P) (h : m ∣ 5*q) :
    P.hit 0 0 q 0 := by
  obtain ⟨i,hi⟩ := h
  rw [d,mul_assoc] at hi
  have e := mul_left_cancel₀ g hi
  rw [e]
  apply rewrite_hit (P.scale i (isolate s w)) <;> ring

theorem five_case [IsDomain R] (h : sound P m 0 0)
    (g : (5:R) ≠ 0) (d : m=5*l)
    (hp : test π) (ht : π t=0) (h2 : IsUnit (2:k))
    (hu : P.hit 2 (2*t) 0 0) (hv : P.hit (2*t) 2 0 0)
    (hw : P.hit 0 (2*m) l 0)
    {x y v c : R} (hj : P.hit x y v c) (hc : IsUnit c) :
    covers P m 0 0 := by
  have s := two_signs (pair_det hp ht h2) hu hv
  intro i j w r ok
  exact finish h (head s hj hc) (fun _ hq => fives g d hw s hq) ok

theorem orthogonal {m l : R} (h : m=5*l) (q t : R) :
    25*q+5*(m*t-5*q)=5*m*t ∧
    10*q+5*(l*t-2*q)=m*t ∧
    5*(l*t-2*q)+(m*t-5*q)=2*m*t-15*q := by
  rw [h]
  exact ⟨by ring,by ring,by ring⟩

end Pivot
