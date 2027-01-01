import QuadricSplitExact

namespace QuadricSplit

def stopAt (m r : ℕ) := (2*r+m-1)/m
def last (p r m : ℕ) := p + r - stopAt m r
def floorCodim (p r m : ℕ) := 2*p - last p r m

theorem iff_visible {m j r : ℕ} (hm : 2 ≤ m) (hr : 1 ≤ r) :
    stopAt m r ≤ j ↔ 2*r ≤ m*j := by
  rw [stopAt,← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul (by omega),Nat.succ_mul j m,
    Nat.mul_comm j m]
  omega

theorem limit_index {m r : ℕ} (hm : 2 ≤ m) (hr : 2 ≤ r) :
    1 ≤ stopAt m r ∧ stopAt m r ≤ r := by
  have g : 2*r ≤ m*r := Nat.mul_le_mul_right _ hm
  have h := iff_visible (j:=0) hm (r:=r) (by omega)
  simp only [Nat.mul_zero] at h
  exact ⟨by omega,(iff_visible hm (by omega)).mpr g⟩

theorem three_index (p r : ℕ) :
    last p r 3 = p + r/3 := by
  unfold last stopAt
  omega

theorem hit_depth {p r m c : ℕ} (hc : 1 ≤ c) :
    floorCodim p r m < c ↔ 2*p+1-c ≤ last p r m := by
  unfold floorCodim
  omega

theorem vanishing_Cech {p r m i q : ℕ} (hi : i ≤ last p r m)
    (hq : q < floorCodim p r m) : i + q < 2*p := by
  unfold floorCodim at hq
  omega

theorem local_depth {p r m c i q : ℕ}
    (hc : floorCodim p r m < c) (hi : last p r m < i)
    (hq : i + q = 2*p+1) : q < c := by
  have := (hit_depth (p:=p) (r:=r) (m:=m) (show 1 ≤ c by omega)).mp hc
  omega

theorem generic_case {p : ℕ} : floorCodim p (3*p) 3 = 0 := by
  rw [floorCodim,three_index]
  omega

theorem long_case (p : ℕ) : last p (3*(p+1)) 3 = 2*p+1 := by
  rw [three_index]
  omega

theorem shift_index {m p : ℕ} (hm : 2 ≤ m) (hp : 1 ≤ p) :
    floorCodim p (p+1) m = stopAt m (p+1) - 1 := by
  obtain ⟨_,_⟩ := limit_index hm (show 2 ≤ p+1 by omega)
  unfold floorCodim last
  omega

theorem final_jump {m p : ℕ} (hm : 2 ≤ m) (hp : 1 ≤ p) :
    floorCodim p (p+1) m = 0 ↔ 2*p+2 ≤ m := by
  rw [shift_index hm hp,Nat.sub_eq_zero_iff_le,iff_visible hm (by omega)]
  omega

end QuadricSplit
