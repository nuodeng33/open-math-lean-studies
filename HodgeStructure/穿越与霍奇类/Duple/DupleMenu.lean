import DupleSlots

namespace Duple

structure Menu where
  paired : ℕ
  left : ℕ
  right : ℕ
  pure : ℕ
  plusL : ℕ
  plusR : ℕ

def allowed (u v l : ℕ) (z w : ℤ) (M : Menu) :=
  M.paired + M.left = u ∧ M.paired + M.right = v ∧
  M.paired + M.left + M.right + M.pure = l ∧
  M.plusL ≤ M.right + M.pure ∧ M.plusR ≤ M.left + M.pure ∧
  2*(M.plusL:ℤ)-l=z ∧ 2*(M.plusR:ℤ)-l=w

def feasible (u v l t : ℕ) (z w : ℤ) :=
  ∃ M, allowed u v l z w M ∧ M.paired=t

def limits (u v l : ℕ) (z w : ℤ) :=
  (-(l:ℤ) ≤ z ∧ z+2*u≤l ∧ (z-l)%2=0) ∧
  (-(l:ℤ) ≤ w ∧ w+2*v≤l ∧ (w-l)%2=0)

theorem characterize (u v l t : ℕ) (z w : ℤ) :
    feasible u v l t z w ↔ limits u v l z w ∧ u+v ≤ l+t ∧ t≤u ∧ t≤v := by
  unfold feasible allowed limits
  constructor
  · rintro ⟨M,hm,ht⟩
    omega
  · intro h
    refine ⟨⟨t,u-t,v-t,l+t-(u+v),((l+z)/2).toNat,((l+w)/2).toNat⟩,?_,rfl⟩
    dsimp
    omega

variable {u v l : ℕ} {z w : ℤ}

theorem minimum (h : limits u v l z w) :
    feasible u v l (u+v-l) z w ∧ ∀ t, feasible u v l t z w → u+v-l ≤ t := by
  simp only [characterize]
  unfold limits at *
  constructor
  · omega
  · intro t ht
    omega

theorem equality (h : limits u v l z w) :
    feasible u v l 0 z w ↔ u+v ≤ l := by
  rw [characterize]
  simp [h]

theorem diagonal (m t : ℕ) :
    feasible m m m t (-(m:ℤ)) (-(m:ℤ)) ↔ t=m := by
  rw [characterize]
  unfold limits
  omega

end Duple
