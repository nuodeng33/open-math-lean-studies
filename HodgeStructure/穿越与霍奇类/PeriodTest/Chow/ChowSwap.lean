import ChowJet

/-! The two independent rows, cleared of the scalar denominators. -/
namespace ChowRows

variable {K : Type*} [Field K] [Algebra ℚ K] {D E : Derivation ℚ K K}
variable (w x y : Col D E) (J : K) (n : ℕ)

def rowA (F : K) := n * (x.a*y.b+x.b*y.a)*F - 2*x.a*y.a*D F

def rowZ (F : K) :=
  2*(n+1 : K)^2*n*(x.b*y.c+x.c*y.b)*F -
  2*(n+1 : K)*n*(x.a*y.c+x.c*y.a)*D F -
  4*(n+1 : K)^2*x.b*y.b*E F +
  (x.a*y.b+x.b*y.a)*((n+1 : K)*(n+2 : K)*D (E F) - (n : K)^2*E (D F)) +
  x.a*y.a*(-2*(n+1 : K)*D (D (E F))+2*n*D (E (D F)))

theorem evalA (hx : x.a ≠ 0) (hL : L x y ≠ 0) (hJ : D J = 0) :
    rowA x y n (R w x y J n) = n * J * C w x y ^ n := by
  rw [rowA,dR w x y J n hx hJ]
  have aux : (x.a*y.b+x.b*y.a)-2*x.a*y.a*U x = L x y := by
    unfold U L
    field_simp
    ring
  calc
    _ = n * L x y * R w x y J n := by rw [← aux]; ring
    _ = _ := by rw [R]; field_simp

omit [Algebra ℚ K] in
set_option maxHeartbeats 1300000 in
theorem rawCancellation (a b c d e f p q h N : K) (ha : a ≠ 0) :
    let u := b/a
    let s := c/a
    let k := N*s*p+(N+1)*h
    2*(N+1)^2*N*(b*f+c*e)*p -
    2*(N+1)*N*(a*f+c*d)*((N+1)*u*p) -
    4*(N+1)^2*b*e*q +
    (a*e+b*d)*((N+1)*(N+2)*((N+2)*u*q-k)-N^2*((N+1)*(s*p+u*q))) +
    a*d*(-2*(N+1)*((N+1)*(N+2)*u^2*q-2*(N+1)*u*k) +
      2*N*((N+1)*u*(N*s*p+(N+1)*u*q-k))) =
       -(N+1)^2*(N+2)*(a*e-b*d)*h := by
  dsimp only
  field_simp
  ring

theorem evalZ (hx : x.a ≠ 0) (hL : L x y ≠ 0) (hJ : D J = 0) (gJ : E J = 0) :
    rowZ x y n (R w x y J (n+1)) =
        -(n+1 : K)^2*(n+2 : K)*T w x y*J*C w x y^n := by
  unfold rowZ
  rw [ddeR w x y J n hx hL hJ gJ, dedR w x y J n hx hL hJ gJ,
    deR w x y J n hx hL hJ gJ, edR w x y J n hx hJ,dR w x y J _ hx hJ,Nat.cast_succ]
  refine (rawCancellation x.a x.b x.c y.a y.b y.c
      (R w x y J (n+1)) (E (R w x y J (n+1))) (T w x y*R w x y J n) n hx).trans ?_
  change -(n+1 : K)^2*(n+2 : K)*L x y*(T w x y*R w x y J n) = _
  rw [R]
  field_simp

theorem addA (p q : K) : rowA x y n (p+q) = rowA x y n p + rowA y x n q := by
  unfold rowA
  rw [map_add]
  ring

theorem addZ (p q : K) : rowZ x y n (p+q) = rowZ x y n p + rowZ y x n q := by
  unfold rowZ
  simp only [map_add]
  ring

end ChowRows