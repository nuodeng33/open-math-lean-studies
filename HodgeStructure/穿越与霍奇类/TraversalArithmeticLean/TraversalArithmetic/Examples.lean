import TraversalArithmetic.Height

namespace TraversalArithmetic

abbrev Quad := ℕ × ℕ × ℕ × ℕ

def tableValue (n : ℕ) (e : Quad) (t : ℕ) : ℤ :=
  ↑((e.1*t)%n + (e.2.1*t)%n + (e.2.2.1*t)%n + (e.2.2.2*t)%n) - 2 * (n : ℤ)

def Collision (n : ℕ) (e f : Quad) (a : ℕ) : Prop :=
  (∀ t : Fin n, t.val.Coprime n →
    |tableValue n e (a*t.val)| = |tableValue n f t.val|) ∧
  (∃ t : Fin n, t.val.Coprime n ∧ tableValue n e (a*t.val) ≠ tableValue n f t.val) ∧
  (∃ t : Fin n, t.val.Coprime n ∧ tableValue n e (a*t.val) ≠ -tableValue n f t.val)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem boundary29 :
    Collision 29 (1,2,7,19) (1,2,7,19) 12 ∧
    Collision 29 (1,4,26,27) (1,4,26,27) 12 ∧
    Collision 29 (1,4,5,19) (1,7,24,26) 12 ∧
    Collision 29 (1,4,7,17) (1,12,18,27) 6 := by
  unfold Collision
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem ramified_examples :
    Collision 16 (1,1,4,10) (2,3,3,8) 1 ∧
    Collision 25 (1,4,6,14) (2,2,5,16) 1 ∧
    Collision 27 (2,3,7,15) (1,1,9,16) 1 := by
  unfold Collision
  decide

end TraversalArithmetic
