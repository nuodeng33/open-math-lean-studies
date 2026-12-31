import SymCostMany

namespace SymCost

def Band (t A B r k : ℕ) : Prop :=
  ∃ p q : ℕ, p+q=r ∧ t*r+2*A*p ≤ t*k ∧ t*r+2*B*q ≤ t*k

variable {t A B r k q : ℕ}

theorem band_exact (hA : 0 < A) (hB : 0 < B) :
    Band t A B r (r+2*q) ↔ RectCap.balance A B t r q := by
  rw [← RectCap.cut hA hB]
  unfold Band RectCap.feasible
  simp only [Nat.mul_add t r,show t*(2*q)=2*(t*q) by ring,
    Nat.mul_assoc 2 A,Nat.mul_assoc 2 B]
  constructor
  · rintro ⟨a,b,e,h,f⟩
    exact ⟨a,b,e,by omega,by omega⟩
  · rintro ⟨a,b,e,h,f⟩
    exact ⟨a,b,e,by omega,by omega⟩

theorem band_shrink {s u q : ℕ} (hs : s ≤ r) (hw : q ≤ s) (hk : u+q ≤ k)
    (h : Band t A B (r-q) u) : Band t A B (r-s) (k-s) := by
  obtain ⟨p,y,he,hp,hy⟩ := h
  let x := min p (r-s)
  let z := r-s-x
  have hx : x ≤ p := min_le_left _ _
  have hz : z ≤ y := by unfold z x;omega
  refine ⟨x,z,by unfold z x;omega,?_,?_⟩
  · have hi := Nat.mul_le_mul_left t (show (r-s)+u ≤ (r-q)+(k-s) by omega)
    rw [Nat.mul_add,Nat.mul_add] at hi
    have hh := Nat.mul_le_mul_left (2*A) hx
    omega
  · have hi := Nat.mul_le_mul_left t (show (r-s)+u ≤ (r-q)+(k-s) by omega)
    rw [Nat.mul_add,Nat.mul_add] at hi
    have hh := Nat.mul_le_mul_left (2*B) hz
    omega

theorem strict_spread {p : ℕ} {z : ℚ} (ht : t*r+2*A*(p+1)>t*k)
    (he : (t:ℚ)*r + A*z ≤ t*(k:ℚ)) : z < 2*(p+1:ℚ) := by
  have ht' : (t:ℚ)*k < (t:ℚ)*r+2*A*(p+1:ℚ) := by exact_mod_cast ht
  by_contra! hh
  have hw := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg A)
  linarith only [hw,he,ht']

theorem gap_spread {p q : ℕ} (e : p+q+1=r)
    (hl : t*k < t*r+2*A*(p+1)) (hr : t*k < t*r+2*B*(q+1))
    (hc : (A+t)*(p+1)+(B+t)*(q+1) ≤ t*k) : False := by
  have he : t*r+2*A*(p+1) + (t*r+2*B*(q+1))+2*t =
      2*((A+t)*(p+1)+(B+t)*(q+1)) := by rw [← e];ring
  omega

theorem rounded_band (z : ℚ) (hle : r ≤ k)
    (hp : (t:ℚ)*r + A*((r:ℚ)-z) ≤ t*(k:ℚ))
    (hn : (t:ℚ)*r + B*((r:ℚ)+z) ≤ t*(k:ℚ))
    (h : ∀ p q : ℕ, 2*(p : ℚ) < r-z → 2*(q : ℚ) < r+z →
      (A+t)*(p+1) + (B+t)*(q+1) ≤ t*k) : Band t A B r k := by
  let p := Nat.findGreatest (fun i => t*r + 2*A*i ≤ t*k) r
  have hpm : p ≤ r := Nat.findGreatest_le _
  have hpk : t*r + 2*A*p ≤ t*k :=
    Nat.findGreatest_spec (P:=fun i => t*r + 2*A*i ≤ t*k) (Nat.zero_le r)
      (by simpa only [mul_zero,add_zero] using Nat.mul_le_mul_left t hle)
  refine ⟨p,r-p,by omega,hpk,?_⟩
  by_contra! hu
  have hpm' : p+1 ≤ r := by
    by_contra! h'
    rw [show r-p = 0 by omega,mul_zero,add_zero] at hu
    exact hu.not_ge (Nat.mul_le_mul_left t hle)
  let q := r-p-1
  have he : p+q+1=r := by unfold q;omega
  have ha : t*k < t*r + 2*A*(p+1) := lt_of_not_ge
    (Nat.findGreatest_is_greatest (P:=fun i => t*r + 2*A*i ≤ t*k)
      (n:=r) (show p < p+1 from Nat.lt_succ_self _) hpm')
  have hb : t*k < t*r + 2*B*(q+1) := by rw [show q+1=r-p by omega];exact hu
  have hp' := strict_spread ha hp
  have hn' := strict_spread hb hn
  have he' : (p : ℚ) + q + 1 = r := by exact_mod_cast he
  exact gap_spread he ha hb (h p q (by linarith) (by linarith))

end SymCost
