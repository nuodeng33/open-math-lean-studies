module

public import TaperedConstruction.Layout

@[expose] public section

namespace MultiplicationBudget.TaperedConstruction.Geometric
open Polynomial
noncomputable section

open Rows

theorem mass_head {M a h k : ℕ} (hk : k+1 ≤ h) :
    mass h (layout M a h (k+1)) = M*2^k := by
  rw [layout,mass,ite_eq_left le_rfl,past (by omega : h-1 < h),add_zero]
  rfl

/-- Induction conditions on the unplaced tail of the rows. -/
structure Tail (p : Widths) (s z M a h k : ℕ) : Prop where
  copies : 0 < M
  level : k ≤ h
  upper : h ≤ s
  lower : s ≤ 2*(h-k)
  half : ∀ t ≤ s, p.w 0 ≤ 2*p.w t
  active : ∀ t ≤ h, p.w t = a + mass t (layout M a h k)
  prior : s=h ∨ p.w (h+1) ≤ a
  small : 2^k*(s+1)^2 ≤ 2^h
  large : 512*2^h ≤ (M*2^k)*s^2
  last : z = 8*p.w 0*2^(h-k)

namespace Tail
variable {p : Widths} {s z M a h k : ℕ}

theorem drop (u : Tail p s z M a h (k+1)) :
    Tail p s z M (a+M*2^k) (h-1) k := by
  have hu := u.level
  have ht := u.upper
  have hl := u.lower
  have eq : h-1-k = h-(k+1) := by omega
  have he : (2:ℕ)^h = 2^(h-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
  refine ⟨u.copies,by omega,by omega,by omega,u.half,?_,Or.inr ?_,?_,?_,by rw [eq,u.last]⟩
  · intro t h'
    rw [u.active _ (by omega),layout,mass,ite_eq_left (by exact le_trans h' (Nat.sub_le _ _)),
      ← Nat.add_assoc]
    rfl
  · rw [Nat.sub_add_cancel (by omega),u.active h le_rfl,mass_head hu]
  · have hs := u.small
    rw [he,pow_succ] at hs
    linarith
  · have hs := u.large
    rw [he,pow_succ] at hs
    linarith

theorem valid (u : Tail p s z M a h k) {C : ℕ} (hp : 0 < C) (hs : C ≤ 2^k)
    (hn : M*C ≤ mass h (layout M a h k)) :
    Row.Valid ⟨a,h,M,C⟩ p s := by
  have wh := u.active h le_rfl
  have hl := u.half h u.upper
  have hd := p.W_bounds hl
  have ha := p.w_le h
  refine ⟨Nat.mul_pos u.copies hp,?_,u.upper,?_,?_⟩
  · change a+M*C ≤ p.w 0
    omega
  · intro j hj
    change j < M*C at hj
    change p.stop s (a+j) = h
    exact p.stop_last (by omega) u.upper (u.prior.imp_right (fun h' => by omega))
  · change C*(p.L h+p.N h) ≤ p.cap h
    have hu := pow_le_pow_left₀ (Nat.zero_le (h+1)) (Nat.add_le_add_right u.upper 1) 2
    have hx := (Nat.mul_le_mul hs hu).trans u.small
    rw [Widths.cap]
    linarith only [Nat.mul_le_mul_left C hd.2,Nat.mul_le_mul_left (p.w 0) hx,
      Nat.zero_le (p.w 0 * 2^h)]

theorem room (u : Tail p s z M a h (k+1)) :
    p.cap h + p.cap h ≤ length p (layout M (a+M*2^k) (h-1) k) + z := by
  have hp := u.level
  have hu := u.upper
  have hs : s ≤ 2*h := by have := u.lower; omega
  have h₀ := (p.W_bounds (u.half (h-1) (by omega))).1
  rw [Nat.sub_add_cancel (by omega)] at h₀
  have h₁ := Nat.pow_le_pow_left hs 2
  have h₂ : (M*2^k)*(p.L (h-1)+p.N (h-1)) ≤
      2 * length p (layout M (a+M*2^k) (h-1) k) := by
    cases k with
    | zero => simp [layout,length,Row.length,Row.stride,Row.count];omega
    | succ k =>
      rw [layout,length,Row.length,Row.stride,Row.count]
      dsimp only
      rw [pow_succ]
      ring_nf
      omega
  have h₃ := u.large
  rw [pow_succ] at h₃
  rw [Widths.cap]
  linarith only [h₂,Nat.mul_le_mul_left (M*2^k) h₀,Nat.mul_le_mul_left (M*2^k*p.w 0) h₁,
    Nat.mul_le_mul_left (p.w 0) h₃,
    Nat.zero_le (p.w 0 * 2^h),Nat.zero_le z]

theorem fit (u : Tail p s z M a h k) : Fits p s z a (layout M a h k) := by
  induction k generalizing a h with
  | zero =>
    rw [layout]
    apply Fits.cons (u.valid zero_lt_one (by simp) (by simp [layout,mass,Row.count]))
    · rw [length,u.last,Nat.sub_zero,Widths.cap]
      exact le_of_eq (by ring)
    · exact Fits.nil _
  | succ k ih =>
    rw [layout]
    apply Fits.cons (u.valid (by positivity) (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
      (mass_head u.level).ge)
    · exact u.room
    · exact ih u.drop

end Tail
end
end MultiplicationBudget.TaperedConstruction.Geometric
