import TenRows
namespace FermatSigns

def total (r : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => total r n + r n

theorem const_five (d : Nat → Int) (c : Int)
    (symm : ∀ i, d (i+5) = d i)
    (test : ∀ i, d (i+1)+d i = c)
    (empty : ∃ j, d j = 0) :
    ∀ i, d i = 0 := by
  have force : ∀ i, 2*d i = c := by
    intro i
    have h₀ := test i
    have h₁ := test (i+1)
    have h₂ := test (i+2)
    have h₃ := test (i+3)
    have h₄ := test (i+4)
    have h₅ := symm i
    simp only [Nat.add_assoc, Nat.reduceAdd] at h₁ h₂ h₃ h₄
    omega
  obtain ⟨j,hj⟩ := empty
  intro i
  have p := force i
  have q := force j
  omega

theorem two_laps (r : Nat → Int) (n : Nat) (symm : ∀ i, r (i+n) = r i) :
    total r (n+n) = 2 * total r n := by
  have aux (k : Nat) : total r (k+n) = total r n + total r k := by
    induction k with
    | zero => simp [total]
    | succ k ih =>
      rw [Nat.succ_add,total,total,ih,symm]
      omega
  have := aux n
  omega

theorem eliminate_eleven (r : Nat → Int)
    (per : ∀ i, r (i+10)=r i)
    (test : ∀ i, r (i+1) - r (i+6)=r i - r (i+5))
    (odd : total r 10 % 2=1) : False := by
  let a (i : Nat) := r (i+5) - r i
  have anti : ∀ i, a (i+5) = -a i := by
    intro i
    unfold a
    have := per i
    change r (i+10) - r (i+5) = -(r (i+5) - r i)
    omega
  have flat : ∀ i, a (i+1) = a i := by
    intro i
    unfold a
    have := test i
    change r (i+6) - r (i+1) = r (i+5) - r i
    omega
  have symm : ∀ i, r (i+5) = r i := by
    intro i
    have := uniform a 5 anti flat i
    unfold a at this
    omega
  have : total r 10 = 2 * total r 5 := two_laps r 5 symm
  omega

theorem eliminate_thirteen (b r : Int)
    (even : b = 2 * r)
    (four : (6 - 2*b) % 4 = 0) : False := by
  omega

end FermatSigns
