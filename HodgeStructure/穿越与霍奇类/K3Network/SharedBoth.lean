import SharedDrop

namespace KSShared
variable {K X : Type} [Field K] {d n g a : ℕ}

theorem genus (G : Curves d g a) (k b : ℕ) (hk : k ≤ d) (hb : 1 < k) (hb' : 0 < b)
    (hn : 5*((b-1)*(b-1)+1)+1 < 3072*k)
    (hi : 2*((b-1)*(b-1)+1) < 9*(k*k+1)+2) :
    b ≤ a := by
  by_contra ha
  have hs : a*a ≤ (b-1)*(b-1) := Nat.mul_le_mul (by omega) (by omega)
  have hm := G.adjunction
  have hh := Nat.mul_le_mul hk hk
  rcases G.type with ht | h
  · omega
  · have := h (by omega)
    omega

theorem low (T : Rows K X 512 n d) (G : Curves d g a) (hn : n ≤ 5)
    (ht : T.Residual) : 1122 ≤ n*a := by
  have hc := T.drop ht (by decide)
  have h : n=2 ∨ n=3 ∨ n=4 ∨ n=5 := by
    have := T.several (by decide)
    omega
  rcases h with rfl|rfl|rfl|rfl
  · have := genus G 512 561 (by simpa using hc) (by decide) (by decide) (by decide) (by decide)
    omega
  · have := genus G 256 397 (by change 512 ≤ 2*d at hc; omega) (by decide) (by decide)
      (by decide) (by decide)
    omega
  · have := genus G 171 325 (by change 512 ≤ 3*d at hc; omega) (by decide) (by decide)
      (by decide) (by decide)
    omega
  · have := genus G 128 272 (by change 512 ≤ 4*d at hc; omega) (by decide) (by decide)
      (by decide) (by decide)
    omega

theorem large (G : Curves d g a) (hn : 6 ≤ n) (hc : 512 ≤ n*d) : 1122 ≤ n*a := by
  have hspin := G.spin
  have ha := G.adjunction
  by_cases h : 512 ≤ n
  · have hp : 0 < d := by
      by_contra hx
      have hz : d = 0 := by omega
      rw [hz,Nat.mul_zero] at hc
      omega
    have h₂ : 3 ≤ a := by
      by_contra hx
      have he : a*a ≤ 2*2 := Nat.mul_le_mul (by omega) (by omega)
      omega
    exact Nat.le_trans (show 1122 ≤ 512*3 by decide) (Nat.mul_le_mul h h₂)
  by_contra hx
  have hm : n*n ≤ n*511 := Nat.mul_le_mul_left _ (by omega)
  have hA : (n*a)*(n*a) ≤ 1121*1121 := Nat.mul_le_mul (by omega) (by omega)
  have hB : 512*n*512 ≤ (n*n)*(512*d) := by
    have hv := Nat.mul_le_mul_left (512*n) hc
    exact Nat.le_trans hv (le_of_eq (by ac_rfl))
  have hC : (n*n)*(512*d) ≤ n*n+(n*a)*(n*a) := by
    have hv := Nat.mul_le_mul_left (n*n) (Nat.le_trans hspin ha)
    rw [Nat.mul_add,Nat.mul_one] at hv
    exact Nat.le_trans hv (le_of_eq (by congr 1; ac_rfl))
  rw [Nat.mul_comm n 511] at hm
  rw [Nat.mul_comm (512*n) 512] at hB
  omega

theorem raised (T : Form K X 512 n d) (G : Curves d g a)
    (ht : n ≤ 5 → T.toRows.Residual) : 1122 ≤ n*a := by
  by_cases h : n ≤ 5
  · exact low T.toRows G h (ht h)
  · exact large G (by omega) T.toRows.cost

theorem both {Y : Type} {n' g' a' : ℕ}
    (L : Form K X 512 n d) (R : Form K Y 512 n' d)
    (A : Curves d g a) (B : Curves d g' a') :
    (796 ≤ n'*a ∧ 796 ≤ n*a') ∧
    ((n ≤ 5 → L.toRows.Residual) → (n' ≤ 5 → R.toRows.Residual) →
     1122 ≤ n'*a ∧ 1122 ≤ n*a') :=
  ⟨bound L R A B, fun hL hR => ⟨raised R A hR, raised L B hL⟩⟩

end KSShared
