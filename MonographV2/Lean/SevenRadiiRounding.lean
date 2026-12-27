import SevenArithmeticLink
namespace ChapterSixVolume

theorem floor_div_lower (x y : ℕ) (hy : 0<y) : ((x/y:ℕ):ℝ) ≤ (x:ℝ)/y := by
  have hy' : 0<(y:ℝ):=by exact_mod_cast hy
  apply (le_div_iff₀ hy').mpr
  exact_mod_cast Nat.div_mul_le_self x y

theorem ceil_div_upper (x y : ℕ) (hy : 0<y) : (x:ℝ)/y ≤ (ceilDiv x y:ℝ) := by
  have hy' : 0<(y:ℝ):=by exact_mod_cast hy
  apply (div_le_iff₀ hy').mpr
  unfold ceilDiv
  have hdiv := Nat.div_add_mod (x+y-1) y
  rw [Nat.mul_comm] at hdiv
  have hm := Nat.mod_lt (x+y-1) hy
  have h : x≤((x+y-1)/y)*y := by omega
  exact_mod_cast h

/-- The actual rad calculation rounds the original analytic cell radius
(C*k_lo)^m / t_hi^(m-2odd) down to a multiple of 2^-36. The symbols
Cn,Cd,A,B are the exact published constants of the arithmetic table. -/
theorem rad_lower (n k j : ℕ) (hn : 0<n) :
    scaleNat U (rad n k j) ≤
      (((Cn:ℝ)*k/Cd)^e j)/(((A:ℝ)*n/B)^(e j-2*(j%2))) := by
  unfold rad scaleNat
  let q := e j-2*(j%2)
  let numerator : ℕ := U*(Cn*k)^e j*B^q
  let denominator : ℕ := Cd^e j*(A*n)^q
  have hden : 0<denominator := by
    unfold denominator
    apply Nat.mul_pos
    · exact Nat.pow_pos (by decide +kernel)
    · exact Nat.pow_pos (Nat.mul_pos (by decide +kernel) hn)
  have he : ((numerator/denominator:ℕ):ℝ)/U ≤ (numerator:ℝ)/denominator/U :=
    div_le_div_of_nonneg_right (floor_div_lower _ _ hden) (Nat.cast_nonneg _)
  apply he.trans_eq
  dsimp [numerator,denominator,q]
  push_cast
  simp only [div_pow]
  have h1 : (U:ℝ)≠0 := by norm_num [U]
  have h2 : (Cd:ℝ)≠0 := by norm_num [Cd]
  have h3 : (A:ℝ)≠0 := by norm_num [A]
  have h4 : (B:ℝ)≠0 := by norm_num [B]
  have h5 : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  field_simp

#print axioms ceil_div_upper
#print axioms rad_lower
end ChapterSixVolume
