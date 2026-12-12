import Mathlib.Tactic

namespace MF25.EighthWeights

abbrev Bits := Fin 2 × Fin 2 × Fin 2

def residue (d : ℕ) : Fin 8 := ⟨d % 8, Nat.mod_lt _ (by decide)⟩

def table : Fin 8 → ℕ
  | 0 => 0
  | 1 => 3
  | 2 => 1
  | 3 => 3
  | 4 => 1
  | 5 => 4
  | 6 => 2
  | 7 => 2

def w (d : ℕ) : ℕ := table (residue d)

def decode : Fin 8 → Bits
  | 0 => (0, 0, 0)
  | 1 => (1, 1, 0)
  | 2 => (0, 1, 0)
  | 3 => (1, 0, 1)
  | 4 => (0, 0, 1)
  | 5 => (1, 1, 1)
  | 6 => (0, 1, 1)
  | 7 => (1, 0, 0)

def bits (d : ℕ) : Bits := decode (residue d)

def encode (p : Bits) : Fin 8 :=
  residue (7 * p.1.val + 2 * p.2.1.val + 4 * p.2.2.val)

def score (p : Bits) : ℕ := 2 * p.1.val + p.2.1.val + p.2.2.val

def disjointBits (p q : Bits) : Prop :=
  (p.1 = 0 ∨ q.1 = 0) ∧ (p.2.1 = 0 ∨ q.2.1 = 0) ∧ (p.2.2 = 0 ∨ q.2.2 = 0)

theorem encode_bits (d : ℕ) : encode (bits d) = residue d := by
  have right : ∀ r : Fin 8, encode (decode r) = r := by decide
  exact right (residue d)

theorem unique_bits (d : ℕ) : ∃! p : Bits, encode p = residue d := by
  have left : ∀ p : Bits, decode (encode p) = p := by decide
  refine ⟨bits d, encode_bits d, ?_⟩
  intro p hp
  exact (left p).symm.trans (congrArg decode hp)

theorem weight_score (d : ℕ) : w d = score (bits d) := by
  have h : ∀ r : Fin 8, table r = score (decode r) := by decide
  exact h (residue d)

theorem residue_add (i j : ℕ) : residue (i + j) = residue i + residue j := by
  apply Fin.ext
  exact Nat.add_mod i j 8

set_option maxHeartbeats 1000000 in
theorem subadditive (i j : ℕ) : w (i + j) ≤ w i + w j := by
  have h : ∀ r s : Fin 8, table (r + s) ≤ table r + table s := by decide
  unfold w
  rw [residue_add]
  exact h _ _

set_option maxHeartbeats 1000000 in
theorem equality_iff (i j : ℕ) :
    w (i + j) = w i + w j ↔ disjointBits (bits i) (bits j) := by
  have h : ∀ r s : Fin 8, table (r + s) = table r + table s ↔
      disjointBits (decode r) (decode s) := by
    unfold disjointBits
    decide
  unfold w bits
  rw [residue_add]
  exact h _ _

#print axioms encode_bits
#print axioms unique_bits
#print axioms weight_score
#print axioms residue_add
#print axioms subadditive
#print axioms equality_iff

end MF25.EighthWeights
