import ChowSwap

/-! Recovery of the full intermediate highest vector from two lower-degree rows. -/
namespace ChowRows

variable {K : Type*} [Field K] [Algebra ℚ K] {D E : Derivation ℚ K K}
variable (w x y : Col D E) (a n : ℕ)

def lower := R w x y (T w x y ^ a) n + R w y x (T w x y ^ a) n

theorem flipL (hL : L x y ≠ 0) : L y x ≠ 0 := by
  rw [show L y x = -L x y by unfold L; ring]
  exact neg_ne_zero.mpr hL

theorem flipT : T w y x = -T w x y := by
  unfold T L
  ring

theorem plus (hx : x.a ≠ 0) (hy : y.a ≠ 0) (hL : L x y ≠ 0) :
    rowA x y n (lower w x y a n) =
      n * T w x y^a * (C w x y^n + C w y x^n) := by
  have h : D (T w x y ^ a) = 0 := by simp [dT]
  rw [lower,addA,evalA w x y _ n hx hL h,evalA w y x _ n hy (flipL x y hL) h]
  ring

theorem minus (hx : x.a ≠ 0) (hy : y.a ≠ 0) (hL : L x y ≠ 0) :
    rowZ x y n (lower w x y a (n+1)) =
      (n+1 : K)^2*(n+2 : K)*T w x y^(a+1)*(C w y x^n-C w x y^n) := by
  have h : D (T w x y ^ a) = 0 := by simp [dT]
  have g : E (T w x y ^ a) = 0 := by simp [eT]
  rw [lower,addZ,evalZ w x y _ n hx hL h g,evalZ w y x _ n hy (flipL x y hL) h g,
    flipT,pow_succ]
  ring

theorem recover [CharZero K] (hx : x.a ≠ 0) (hy : y.a ≠ 0) (hL : L x y ≠ 0)
    (hn : n ≠ 0) :
    ((n+1 : K)^2*(n+2 : K)*rowA x y n (lower w x y (a+1) n) +
     n*rowZ x y n (lower w x y a (n+1))) / (2*n*(n+1 : K)^2*(n+2 : K)) =
       T w x y^(a+1) * C w y x^n := by
  have h0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h1 : (n : K)+1 ≠ 0 := by
    rw [← Nat.cast_succ]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have h2 : (n : K)+2 ≠ 0 := by
    simpa [add_assoc,one_add_one_eq_two] using (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (n+1)) : ((n+1+1 : ℕ) : K) ≠ 0)
  rw [plus w x y (a+1) n hx hy hL,minus w x y a n hx hy hL]
  field_simp
  ring

end ChowRows