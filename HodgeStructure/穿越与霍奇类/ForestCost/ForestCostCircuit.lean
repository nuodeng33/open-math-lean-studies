import ForestCostFull

namespace ForestCost

def step (b t : Bool) := if b then !t else t

def off (b t u : Bool) : ℕ := if step b t = u then 0 else 1

def bit (x : Bool) : ℤ := if x then 1 else 0

theorem local_cost (b t u : Bool) :
    size (signed b (bit t) + bit u - bit b) = (off b t u : ℤ) := by
  cases b <;> cases t <;> cases u <;> decide

theorem local_read (b t u : Bool) :
    2 * charge 1 b t u - signed t 1 - signed b (signed u 1) =
      2 * (1 - (off b t u : ℤ)) := by
  cases b <;> cases t <;> cases u <;> decide

def follow : List Bool → Bool → Bool
  | [], t => t
  | b::l,t => follow l (step b t)

def Loss : List Bool → Bool → Bool → ℕ → Prop
  | [], t,u,n => t=u ∧ n=0
  | b::l, t,u,n => ∃ q m, Loss l q u m ∧ n = off b t q + m

theorem path (l : List Bool) (t u : Bool) : Loss l t u 0 ↔ follow l t = u := by
  induction l generalizing t with
  | nil => simp [Loss,follow]
  | cons b l ih =>
    simp only [Loss,follow]
    constructor
    · rintro ⟨q,m,h,e⟩
      have mz : m=0 := by omega
      have z : off b t q=0 := by omega
      simp [off] at z
      subst m
      rw [z]
      exact (ih q).mp h
    · intro h
      exact ⟨_,0,(ih _).mpr h,by simp [off]⟩

theorem flips (l : List Bool) (t : Bool) : follow l (!t) = !(follow l t) := by
  induction l generalizing t with
  | nil => rfl
  | cons b l ih =>
    simp only [follow]
    have h : step b (!t) = !(step b t) := by cases b <;> rfl
    rw [h,ih]

theorem one_bad (b : Bool) (l : List Bool) (t u : Bool)
    (g : follow (b::l) t ≠ u) : Loss (b::l) t u 1 := by
  change follow l (step b t) ≠ u at g
  have p : follow l (!(step b t)) = u := by
    rw [flips]
    revert g
    cases follow l (step b t) <;> cases u <;> decide
  refine ⟨_,0,(path _ _ _).mpr p,?_⟩
  simp [off]

end ForestCost
