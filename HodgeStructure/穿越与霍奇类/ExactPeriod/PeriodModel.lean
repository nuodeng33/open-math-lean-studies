import PeriodSimultaneous

namespace Period

def split : Form (ℤ × ℤ) where
  norm x := x.1^2-x.2^2
  pair x y := 2*(x.1*y.1-x.2*y.2)
  move x y t := (x.1+t*y.1,x.2+t*y.2)
  step x y t := by ring
  spur x y t := by ring

theorem five_split : basis split 5 := by
  refine ⟨(1,1),(4,-4),?_,?_,?_⟩ <;> decide

theorem five_cost (a j : ℕ) : cost 5 a j (-1)=min a ((j+1)/2) := by
  have h : padicValInt 5 (-1)=0 := padicValInt.eq_zero_of_not_dvd (by decide)
  have t : padicValInt 5 2=0 := padicValInt.eq_zero_of_not_dvd (by decide)
  simp only [cost,ite_eq_right (by decide : (-1:ℤ) ≠ 0),h,t,lift]
  omega

theorem five_min (a j : ℕ) :
    (∀ z u k, nullRow 5 a j (-1) z (split.norm u) k →
       test split 5 a j (-1) z k u (5^min a ((j+1)/2))) ∧
    ∃ z u k, nullRow 5 a j (-1) z (split.norm u) k ∧
       ∀ g : ℕ, test split 5 a j (-1) z k u g ↔ g ∣ 5^min a ((j+1)/2) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [←five_cost]
  exact minimum five_split ⟨(0,0),by decide⟩ a j (-1)

end Period
