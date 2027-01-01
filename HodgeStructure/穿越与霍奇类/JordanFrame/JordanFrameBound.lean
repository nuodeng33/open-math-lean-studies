import JordanFrameMinimum

namespace JordanFrame

variable {m l i v H q r d s : ℕ}

theorem linear_min (hi : i≤m) (hv : i-1 ≤ v) :
    m*m-m ≤ height (m+1) m i v := by
  simp only [height,Nat.add_sub_cancel]
  have a := Nat.mul_le_mul_left m (show i ≤ v+1 by omega)
  have b := Nat.sub_add_cancel hi
  apply Nat.sub_le_of_le_add
  nlinarith [congrArg (m*·) b]

theorem price_rank (hm : 2≤m) (hl : 2≤l) (hi : i≤m) (hv : i/l ≤ v)
    (h : height (m+1) m i v < r) : falling m l+1 ≤ r :=
  Nat.succ_le_of_lt (lt_of_le_of_lt (price_bound hm hl hi hv) h)

theorem square (hi : i≤m) (hv : i-1 ≤ v) (h : height (m+1) m i v < r) :
    m*m-m+1 ≤ r :=
  Nat.succ_le_of_lt (lt_of_le_of_lt (linear_min hi hv) h)

theorem inertia (hd : 0<d) (hs : H < s*q) (hr : d*s≤r) : d*H<r*q := by
  calc
    _ < d*(s*q) := Nat.mul_lt_mul_of_pos_left hs hd
    _ = d*s*q := (Nat.mul_assoc _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right q hr

theorem orbit_round (hd : 0<d) (hs : d ∣ r) (h : d*H < r) : d*(H+1) ≤ r := by
  obtain ⟨s,rfl⟩ := hs
  exact Nat.mul_le_mul_left d (Nat.succ_le_of_lt ((Nat.mul_lt_mul_left hd).mp h))

theorem cube_rank (hi : i≤m) (hv : i-1 ≤ v)
    (hs : m+1 ∣ r) (h : (m+1)*height (m+1) m i v < r) :
    (m+1)*(m*m-m+1) ≤ r := by
  apply le_trans _ (orbit_round (by omega) hs h)
  exact Nat.mul_le_mul_left (m+1) (Nat.succ_le_succ (linear_min hi hv))

end JordanFrame
