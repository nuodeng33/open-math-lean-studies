import SymCostTelescoping

namespace SymCost

def centre (a : ℕ) := a*(a-1).choose (a/2)

variable {a h : ℕ}

theorem first_centre (a : ℕ) :
    a.choose (a/2+1)*(a/2+1) = centre a := by
  cases a with
  | zero => decide
  | succ n => rw [centre,Nat.add_sub_cancel,Nat.add_one_mul_choose_eq]

theorem second_centre (ha : a<2*h) :
    (2*h-a).choose (h-(a/2+1)) * (h+(a/2+1)-a)=centre (2*h-a) := by
  let b := 2*h-a
  let k := h-(a/2+1)
  have e : h+(a/2+1)-a=b-k := by unfold b k;omega
  rw [e]
  change b.choose k*(b-k)=centre b
  have hb : 0<b := by unfold b;omega
  have hk : k=b/2 ∨ b-1=k+b/2 := by unfold k b;omega
  have hm : (b-1).choose k=(b-1).choose (b/2) := by
    rcases hk with e|e
    · rw [e]
    · exact Nat.choose_symm_of_eq_add e
  have hi := Nat.choose_mul_succ_eq (b-1) k
  rw [Nat.sub_add_cancel hb,hm,Nat.mul_comm] at hi
  exact hi.symm

theorem room_product (ha : a ≤ 2*h) :
    h*room h a = 2*centre a*centre (2*h-a) := by
  rw [room_sum ha,residue]
  rcases lt_or_eq_of_le ha with h1|h1
  · rw [ite_eq_left (by omega),first_centre,second_centre h1]
  · rw [ite_eq_right (by omega),h1,Nat.sub_self]
    simp [centre]

@[simp] theorem centre_zero : centre 0=0 := by decide

theorem centre_pos (hp : 0<a) : 0<centre a :=
  Nat.mul_pos hp (Nat.choose_pos (by omega))

theorem centre_even (k : ℕ) : centre (2*k+2) = 2*centre (2*k+1) := by
  rw [centre,centre,show (2*k+2)/2=k+1 by omega,show (2*k+1)/2=k by omega,
    show 2*k+2-1=2*k+1 by omega,Nat.add_sub_cancel,show 2*k+2=2*(k+1) by ring]
  have he := Nat.add_one_mul_choose_eq (2*k) k
  rw [he]
  ring

theorem centre_odd (k : ℕ) : k*centre (2*k+1)=(2*k+1)*centre (2*k) := by
  cases k with
  | zero => simp [centre]
  | succ j =>
    let u := j+1
    have he := Nat.choose_mul_succ_eq (2*u-1) u
    rw [Nat.sub_add_cancel (by unfold u;omega),Nat.mul_comm,
      show 2*u-u=u by omega] at he
    change u*centre (2*u+1)=(2*u+1)*centre (2*u)
    rw [centre,centre,Nat.add_sub_cancel,show (2*u+1)/2=u by omega,show (2*u)/2=u by omega]
    rw [he]
    ring

theorem room_middle (hh : 0<h) :
    room h h=2*h*((h-1).choose (h/2) * (h-1).choose (h/2)) := by
  apply Nat.eq_of_mul_eq_mul_left hh
  rw [room_product (by omega),show 2*h-h=h by omega,centre]
  ring

end SymCost
