import SymCostCentre

namespace SymCost

open Finset
variable {h a : ℕ}

theorem next_odd (s : ℕ) : 2*centre (2*s)<centre (2*s+1) := by
  by_cases h : s=0
  · subst s
    decide
  apply Nat.lt_of_mul_lt_mul_left (a:=s)
  rw [centre_odd,Nat.mul_left_comm]
  have hp : 0<centre (2*s) := centre_pos (by omega)
  linarith only [hp]

theorem move_even (j s : ℕ) :
    centre (2*j+2)*centre (2*s) < centre (2*j+1)*centre (2*s+1) := by
  rw [centre_even,show 2*centre (2*j+1)*centre (2*s) =
    centre (2*j+1)*(2*centre (2*s)) by ring]
  exact Nat.mul_lt_mul_of_pos_left (next_odd _) (centre_pos (by omega))

theorem centre_step (j : ℕ) : (j+1)*centre (2*j+3)=(2*j+3)*2*centre (2*j+1) := by
  have he := centre_odd (j+1)
  rw [show 2*(j+1)=2*j+2 by ring,centre_even,← Nat.mul_assoc] at he
  exact he

theorem move_odd (j s : ℕ) (he : j<s) :
    centre (2*j+1)*centre (2*s+3) < centre (2*j+3)*centre (2*s+1) := by
  have hi : (j+1)*(2*s+3)*2 < (s+1)*(2*j+3)*2 := by linarith
  have hp := Nat.mul_lt_mul_of_pos_right
    (Nat.mul_lt_mul_of_pos_right hi (centre_pos (show 0<2*j+1 by omega)))
    (centre_pos (show 0<2*s+1 by omega))
  apply Nat.lt_of_mul_lt_mul_left (a:=(j+1)*(s+1))
  calc
    _ = (j+1)*((s+1)*centre (2*s+3))*centre (2*j+1) := by ring
    _ = (j+1)*(2*s+3)*2*centre (2*j+1)*centre (2*s+1) := by rw [centre_step];ring
    _ < _ := hp
    _ = (s+1)*((j+1)*centre (2*j+3))*centre (2*s+1) := by rw [centre_step];ring
    _ = _ := by ring

def IsTop (h a : ℕ) : Prop :=
   ∀ i ≤ 2*h, centre i*centre (2*h-i) ≤ centre a*centre (2*h-a)

theorem top_side (hh : 0<h) (ha : a ≤ h) (ht : IsTop h a) :
    a%2=1 ∧ h ≤ a+1 := by
  have hpos : 0<a := by
    by_contra! hs
    have hz := ht 1 (by omega)
    rw [show a=0 by omega,centre_zero,zero_mul] at hz
    exact hz.not_gt (Nat.mul_pos (centre_pos (by decide)) (centre_pos (by omega)))
  have ho : a%2=1 := by
    by_contra! hn
    let j := (a-2)/2
    let s := (2*h-a)/2
    have e := ht (2*j+1) (by unfold j;omega)
    rw [show 2*h-(2*j+1)=2*s+1 by unfold j s;omega,
      show 2*h-a=2*s by unfold s;omega,show a=2*j+2 by unfold j;omega] at e
    exact (move_even j s).not_ge e
  refine ⟨ho,?_⟩
  by_contra! hn
  let j := (a-1)/2
  let s := (2*h-a-3)/2
  have e := ht (2*j+3) (by unfold j;omega)
  rw [show 2*h-(2*j+3)=2*s+1 by unfold j s;omega,
    show 2*h-a=2*s+3 by unfold s;omega,show a=2*j+1 by unfold j;omega] at e
  exact (move_odd j s (by unfold j s;omega)).not_ge e

theorem top_value (hh : 0<h) (ha : a ≤ 2*h) (ht : IsTop h a) :
    a%2=1 ∧ (a=h ∨ a+1=h ∨ a=h+1) := by
  by_cases hl : a≤h
  · obtain ⟨ho,hs⟩ := top_side hh hl ht
    omega
  · have ht' : IsTop h (2*h-a) := by
      unfold IsTop
      rw [Nat.sub_sub_self ha,Nat.mul_comm (centre (2*h-a))]
      exact ht
    obtain ⟨ho,hs⟩ := top_side hh (by omega) ht'
    omega

end SymCost
