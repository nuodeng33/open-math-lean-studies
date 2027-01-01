namespace TangentBlow

def used (l : List Int) := (l.map (fun a => a + (a+1))).sum

theorem evenOffset (l : List Int) :
    used l = 2*l.sum + (l.length : Int) := by
  induction l with
  | nil => simp [used]
  | cons a r ih =>
    unfold used at *
    simp only [List.map_cons, List.sum_cons, List.length_cons, Int.natCast_add, Int.natCast_one]
    omega

structure Data where
  pairs : List Int
  other : List Int
  b : Int
  k : Int
  adj : Int
  noether : b + k = 18
  bound : b + (pairs.length : Int) ≥ 6 + (2*pairs.length + other.length : Nat) + 2
  formula : k - (pairs.length : Int) =
      2*(2 - (2*pairs.length + other.length : Nat) + adj)
  trace : adj = used pairs + other.sum

namespace Data

theorem boundK (d : Data) :
    d.k + (d.pairs.length : Int) + d.other.length ≤ 10 := by
  have := d.noether
  have := d.bound
  omega

theorem saturated (d : Data) (full : d.other.length = 0) :
    d.k + (d.pairs.length : Int) = 4 + 4*d.pairs.sum := by
  have e : d.other = [] := List.eq_nil_of_length_eq_zero full
  have h := d.trace
  rw [e, List.sum_nil, evenOffset] at h
  have := d.formula
  omega

theorem belowNine (d : Data) :
    d.k < 9 ∧ (d.k=8 → d.pairs.length=0) := by
  have := d.boundK
  have := d.formula
  have h : d.k + (d.pairs.length : Int) ≠ 10 := by
    intro ht
    have hs := d.saturated (by omega)
    omega
  omega

end Data
end TangentBlow