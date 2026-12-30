/-! Exact thresholds in the determinant-count model for two simple tags. -/
namespace MarkedPrym

def active (D u v a b n : Nat) : Prop :=
  ∃ x y z w t : Nat,
    x ≤ a ∧ y ≤ a ∧ z ≤ b ∧ w ≤ b ∧
    x+D*z = y+D*w ∧ (x ≠ y ∨ z ≠ w) ∧
    n = u*(x+y) + v*(z+w) + 2*t

theorem residual (D x y z w : Nat)
    (h : x+D*z=y+D*w) (a : x ≠ y ∨ z ≠ w) :
    (∃ k, 1 ≤ k ∧ x=y+D*k ∧ w=z+k) ∨
    (∃ k, 1 ≤ k ∧ y=x+D*k ∧ z=w+k) := by
  have hn : z ≠ w := by
    intro e
    rw [e] at h
    omega
  by_cases hw : z < w
  · left
    have he : w=z+(w-z) := by omega
    rw [he, Nat.mul_add] at h
    exact ⟨w-z, by omega, by omega, by omega⟩
  · right
    have he : z=w+(z-w) := by omega
    rw [he, Nat.mul_add] at h
    exact ⟨z-w, by omega, by omega, by omega⟩

theorem lower (D u v a b n : Nat) (ha : active D u v a b n) :
    D ≤ a ∧ 1 ≤ b ∧ u*D+v ≤ n := by
  obtain ⟨x,y,z,w,t,hx,hy,hz,hw,h,non,hn⟩ := ha
  have hd : D ≤ x+y ∧ 1 ≤ z+w ∧ D ≤ a ∧ 1 ≤ b := by
    rcases residual D x y z w h non with ⟨k,hk,e,f⟩ | ⟨k,hk,e,f⟩
    all_goals
      have hD := Nat.mul_le_mul_left D hk
      rw [Nat.mul_one] at hD
      omega
  have p := Nat.mul_le_mul_left u hd.1
  have q := Nat.mul_le_mul_left v hd.2.1
  rw [Nat.mul_one] at q
  omega

theorem attain (D u v a b : Nat) (h : D ≤ a) (k : 1 ≤ b) :
    active D u v a b (u*D+v) := by
  refine ⟨D,0,0,1,0,h,by omega,by omega,k,?_,?_,?_⟩
  all_goals simp

theorem threshold (D u v a b n : Nat) :
    (∃ m ≤ n, active D u v a b m) ↔ D ≤ a ∧ 1 ≤ b ∧ u*D+v ≤ n := by
  constructor
  · rintro ⟨m,hm,h⟩
    have l := lower D u v a b m h
    omega
  · rintro ⟨h,k,t⟩
    exact ⟨_,t,attain D u v a b h k⟩

theorem first_two (D u v x y z w t : Nat)
    (hu : 0 < u) (hv : 0 < v)
    (h : x+D*z=y+D*w) (non : x ≠ y ∨ z ≠ w)
    (tot : u*D+v=u*(x+y)+v*(z+w)+2*t) :
    (x=D ∧ y=0 ∧ z=0 ∧ w=1 ∧ t=0) ∨
    (x=0 ∧ y=D ∧ z=1 ∧ w=0 ∧ t=0) := by
  rcases residual D x y z w h non with ⟨k,hk,e,f⟩ | ⟨k,hk,e,f⟩
  all_goals
    have hD := Nat.mul_le_mul_left D hk
    rw [Nat.mul_one] at hD
    have he : D ≤ x+y := by omega
    have hf : 1 ≤ z+w := by omega
    have p := Nat.mul_le_mul_left u he
    have q := Nat.mul_le_mul_left v hf
    rw [Nat.mul_one] at q
    have hxy : x+y=D := by
      apply Classical.byContradiction
      intro ne
      have l := Nat.mul_lt_mul_of_pos_left (show D < x+y by omega) hu
      omega
    have hzw : z+w=1 := by
      apply Classical.byContradiction
      intro ne
      have l := Nat.mul_lt_mul_of_pos_left (show 1 < z+w by omega) hv
      rw [Nat.mul_one] at l
      omega
    omega

end MarkedPrym
