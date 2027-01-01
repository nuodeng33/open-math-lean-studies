import ResidueFrameCost

namespace ResidueFrame

variable (m : ℕ) (V : Type*) [AddCommGroup V]

def strip : Op (Fin m → V) where
  toFun x i := if h : i.val+1<m then x ⟨i.val+1,h⟩ else 0
  map_zero' := by ext i; split <;> rfl
  map_add' := by intro a b; ext i; simp; split <;> simp

theorem strip_power (r : ℕ) (x : Fin m → V) (i : Fin m) :
    ((strip m V)^r) x i= if h : i.val+r<m then x ⟨i.val+r,h⟩ else 0 := by
  induction r generalizing i with
  | zero =>
    rw [pow_zero,dite_eq_left (by omega)]
    rfl
  | succ r ih =>
    rw [pow_succ']
    change (if h : i.val+1<m then ((strip m V)^r) x ⟨i.val+1,h⟩ else 0) = _
    split
    · rw [ih]
      change (if h : i.val+1+r<m then x ⟨i.val+1+r,h⟩ else 0) = _
      simp only [Nat.add_assoc, Nat.add_comm 1 r]
    · rw [dite_eq_right (by omega)]

theorem strip_regular : regular (strip m V) m := by
  constructor
  intro i j e x hx
  let y : Fin m → V := fun l => if h : i ≤ l.val then x ⟨l.val-i,by omega⟩ else 0
  use y
  ext l
  change ((strip m V)^i) y l = x l
  rw [strip_power]
  split
  · simp [y]
  · change ((strip m V)^j) x = 0 at hx
    have b : j ≤ l.val := by omega
    have a := congrFun hx (⟨l.val-j,by omega⟩:Fin m)
    rw [strip_power,dite_eq_left (by dsimp; omega)] at a
    symm
    simpa using (congrArg x (show (⟨l.val-j+j,by omega⟩:Fin m)=l from
      Fin.ext (Nat.sub_add_cancel b))).symm.trans a

end ResidueFrame
