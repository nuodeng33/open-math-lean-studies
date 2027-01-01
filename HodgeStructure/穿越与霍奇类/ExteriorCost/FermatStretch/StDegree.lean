import StCollapse

namespace FermatStretch

def fac : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fac n

def group (t : Nat) : Nat :=
  fac (3*t)*fac (2*t)*fac t*fac t*fac t

theorem numbers :
    fac 7 = group 1 * 420 ∧
    group 2 = 480 * 2 * group 1 * group 1 ∧
    group 3 = 34020 * group 2 * group 1 ∧
    group 3 = 5443200 * 6 * group 1 * group 1 * group 1 ∧
    fac 14 = group 2 * 542430 + 480 * fac 7 * fac 7 ∧
    fac 21 = group 3 * 665135800 +
      34020 * group 2 * 542430 * fac 7 + 5443200 * fac 7 * fac 7 * fac 7 ∧
    542430 % 27 = 0 ∧ 665135800 % 3 = 1 := by
  decide

theorem residue (h r : Nat)
    (s : fac 14 = group 2*h + 480*fac 7*fac 7)
    (t : fac 21 = group 3*r + 34020*group 2*h*fac 7 + 5443200*fac 7*fac 7*fac 7) :
    h=542430 ∧ r=665135800 ∧ h%27=0 ∧ r%3=1 := by
  obtain ⟨_,_,_,_,a,b,c,d⟩ := numbers
  have hh : 0 < group 2 := by decide
  have rr : 0 < group 3 := by decide
  rw [a] at s
  have p : h=542430 := (Nat.eq_of_mul_eq_mul_left hh (Nat.add_right_cancel s)).symm
  rw [b,p] at t
  have q : r=665135800 :=
    (Nat.eq_of_mul_eq_mul_left rr (Nat.add_right_cancel (Nat.add_right_cancel t))).symm
  rw [p,q]
  exact ⟨rfl,rfl,c,d⟩

end FermatStretch
