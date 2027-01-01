import ContactSlots

namespace TwinContact
variable {R : Type*} [CommRing R] {q : ℕ}

theorem links (x h : R) (hq : 2≤q) (i : ℕ) (hu : i+2<2*q) :
    diagY x h q (i+1) * rightP x h q i = rightP x h q i * diagY x h q i ∧
    diagY x h q i * leftQ x h q i + leftQ x h q i * diagY x h q (i+1) = 0 := by
  rcases lt_trichotomy (i+1) q with h₁|h₁|h₁
  · exact ascend x h h₁
  · exact switching x h hq h₁
  · exact descend x h h₁ hu

theorem link_right (x h : R) (hq : 2≤q) :
    slots (2*q-1) (diagY x h q) * down _ (rightP x h q)
      = down _ (rightP x h q) * slots _ (diagY x h q) := by
  apply Matrix.ext
  intro i j
  rw [slot_mul,mul_slot,down,Matrix.of_apply]
  split
  · rename_i e
    rw [e]
    exact (links x h hq _ (by omega)).1
  · simp

theorem link_left (x h : R) (hq : 2≤q) :
    slots (2*q-1) (diagY x h q) * up _ (leftQ x h q) +
      up _ (leftQ x h q) * slots _ (diagY x h q) = 0 := by
  apply Matrix.ext
  intro i j
  rw [Matrix.add_apply,slot_mul,mul_slot,up,Matrix.of_apply,Matrix.zero_apply]
  split
  · rename_i e
    rw [e]
    exact (links x h hq _ (by omega)).2
  · simp

def incoming (x h : R) (q i : ℕ) := if i+2<2*q then turn x h q i else 0
def outgoing (x h : R) (q i : ℕ) := if 0<i then turn x h q i else 0

theorem calc_in (x h : R) (q : ℕ) :
    up (2*q-1) (leftQ x h q) * down _ (rightP x h q) = slots _ (incoming x h q) := by
  apply Matrix.ext
  intro i j
  rw [down_right,at_slot]
  by_cases hi : i=j
  · subst j
    split
    · rename_i u
      simp [up,incoming,turn_in,show i.val+2<2*q by omega]
    · simp [incoming, show ¬ i.val+2<2*q by omega]
  · rw [ite_eq_right hi]
    split
    · simp [up,show j.val≠i.val from fun e=>hi (Fin.ext e.symm)]
    · rfl

theorem calc_out (x h : R) (q : ℕ) :
    down (2*q-1) (rightP x h q) * up _ (leftQ x h q) = slots _ (outgoing x h q) := by
  apply Matrix.ext
  intro i j
  rw [down_left,at_slot]
  by_cases hi : i=j
  · subst j
    split
    · rename_i u
      simp [up,outgoing,turn_out,u,Nat.sub_add_cancel u]
    · simp [outgoing, show ¬0<i.val by omega]
  · rw [ite_eq_right hi]
    split
    · rename_i u
      simp [up,Nat.sub_add_cancel u,show j.val≠i.val from fun e=>hi (Fin.ext e.symm)]
    · rfl

end TwinContact
