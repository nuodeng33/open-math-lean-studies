import ChowRows

/-! Exact jets of the separated numerator C^n, with an arbitrary invariant factor. -/
namespace ChowRows

variable {K : Type*} [Field K] [Algebra ℚ K] {D E : Derivation ℚ K K}
variable (w x y : Col D E) (J : K) (n : ℕ)

def R := J * C w x y ^ n / L x y
def B := E (L x y) / L x y

theorem nextR : R w x y J (n+1) = C w x y * R w x y J n := by
  unfold R
  rw [pow_succ]
  ring

theorem dR (hx : x.a ≠ 0) (hJ : D J = 0) :
    D (R w x y J n) = n * U x * R w x y J n := by
  induction n with
  | zero =>
    rw [R,D.leibniz_div_const _ _ (dL x y)]
    simp [hJ]
  | succ n ih =>
    rw [nextR, D.leibniz, dC w x y hx, ih, Nat.cast_succ]
    simp only [smul_eq_mul]
    ring

theorem dB (hx : x.a ≠ 0) (hL : L x y ≠ 0) :
    D (B x y) = U x * B x y - S x := by
  rw [B,D.leibniz_div_const _ _ (dL x y), deL x y hx, smul_eq_mul]
  field_simp

theorem eR (hL : L x y ≠ 0) (gJ : E J = 0) :
    E (R w x y J (n+1)) =
      (n+1 : K) * E (C w x y) * R w x y J n - B x y * R w x y J (n+1) := by
  unfold R B
  rw [E.leibniz_div, E.leibniz, E.leibniz_pow, gJ]
  simp only [Nat.add_sub_cancel,nsmul_eq_mul,Nat.cast_succ,smul_eq_mul]
  field_simp
  ring

def loss := n * S x * R w x y J (n+1) + (n+1 : K) * (T w x y * R w x y J n)

theorem deR (hx : x.a ≠ 0) (hL : L x y ≠ 0) (hJ : D J = 0) (gJ : E J = 0) :
    D (E (R w x y J (n+1))) =
       (n+2 : K) * U x * E (R w x y J (n+1)) - loss w x y J n := by
  rw [eR w x y J n hL gJ]
  simp only [map_sub,map_add,Derivation.leibniz,smul_eq_mul,Derivation.map_natCast,
    Derivation.map_one_eq_zero,deC w x y hx,dR w x y J _ hx hJ,dB x y hx hL,Nat.cast_succ]
  rw [loss,nextR]
  ring

theorem dLoss (hx : x.a ≠ 0) (hJ : D J = 0) :
    D (loss w x y J n) = n * U x * loss w x y J n := by
  unfold loss
  simp only [map_add,Derivation.leibniz,smul_eq_mul,Derivation.map_natCast,
    Derivation.map_one_eq_zero,dT,dS,dR w x y J _ hx hJ,Nat.cast_succ]
  ring

theorem ddeR (hx : x.a ≠ 0) (hL : L x y ≠ 0) (hJ : D J = 0) (gJ : E J = 0) :
    D (D (E (R w x y J (n+1)))) =
     (n+1 : K) * (n+2 : K) * U x ^ 2 * E (R w x y J (n+1)) -
       2*(n+1 : K) * U x * loss w x y J n := by
  have d2 : D (2 : K) = 0 := by simpa using D.map_natCast 2
  rw [deR w x y J n hx hL hJ gJ]
  simp only [map_sub,map_add,Derivation.leibniz,smul_eq_mul,Derivation.map_natCast,d2,
    dU,deR w x y J n hx hL hJ gJ,dLoss w x y J n hx hJ]
  ring

theorem edR (hx : x.a ≠ 0) (hJ : D J = 0) :
    E (D (R w x y J (n+1))) =
      (n+1 : K) * (S x * R w x y J (n+1) + U x * E (R w x y J (n+1))) := by
  rw [dR w x y J _ hx hJ]
  simp only [Derivation.leibniz,smul_eq_mul,Derivation.map_natCast,eU,Nat.cast_succ,
    map_add,Derivation.map_one_eq_zero]
  ring

theorem dedR (hx : x.a ≠ 0) (hL : L x y ≠ 0) (hJ : D J = 0) (gJ : E J = 0) :
    D (E (D (R w x y J (n+1)))) =
      (n+1 : K) * U x * (n * S x * R w x y J (n+1) +
        (n+1 : K) * U x * E (R w x y J (n+1)) - loss w x y J n) := by
  rw [edR w x y J n hx hJ]
  simp only [map_add,Derivation.leibniz,smul_eq_mul,Derivation.map_natCast,
    Derivation.map_one_eq_zero,dS,dU,dR w x y J _ hx hJ,
    deR w x y J n hx hL hJ gJ,Nat.cast_succ]
  ring

end ChowRows