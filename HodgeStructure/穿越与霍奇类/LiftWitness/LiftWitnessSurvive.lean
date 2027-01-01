import LiftWitnessSame

namespace LiftWitness

variable {H : ℕ → Type*} [∀ i, AddCommGroup (H i)]

theorem room {l m r : ℕ} (h : l ≤ m) :
    (∃ w, Present l r w ∧ Present m r w) ↔ r*(m-l)+2 ≤ l := by
  have hm := Nat.mul_le_mul_left r h
  rw [Nat.mul_sub]
  constructor
  · rintro ⟨w,h1,h2⟩
    have ha := upper h1 h2
    omega
  · intro he
    refine ⟨r*m+1,?_,?_⟩ <;> unfold Present <;> rw [Nat.succ_mul] <;> omega

def singleHere (r w : ℕ) (a : H r) : Coeffs H :=
  fun i j => if e : r = i then if j = w then (e ▸ a) else 0 else 0

theorem only_here {r w l : ℕ} (a : H r) (h : Present l r w) :
    level l (singleHere r w a) := by
  intro i j h0
  by_cases e : r = i
  · subst i
    have hj : j ≠ w := fun g => h0 (g.symm ▸ h)
    simp [singleHere,hj]
  · simp [singleHere,e]

theorem owns (r w : ℕ) (a : H r) : singleHere r w a r w = a := by
  simp [singleHere]

theorem keep_slot {l m r : ℕ} (h : l ≤ m) (h1 : r*(m-l)+2 ≤ l) (a : H r) :
    ∃ y w, level m y ∧ cut l y r w = a := by
  obtain ⟨w,hw,hm⟩ := (room h).mpr h1
  refine ⟨singleHere r w a,w,only_here _ hm,?_⟩
  rw [cut,ite_eq_left hw,owns]

end LiftWitness
