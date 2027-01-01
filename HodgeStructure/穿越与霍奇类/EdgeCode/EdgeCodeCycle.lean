import EdgeCodePaths

namespace EdgeCode

variable (n : ℕ) [NeZero n]

def edges (f : ZMod n → ZMod n) (i j : ZMod n) := j = i + 1 ∨ j = f i

theorem around (f : ZMod n → ZMod n) : linked (edges n f) 0 := by
  have h : ∀ i : ℕ, Relation.ReflTransGen (edges n f) 0 (i : ZMod n) := by
    intro i
    induction i with
    | zero => rw [Nat.cast_zero]
    | succ i ih => exact .tail ih (Or.inl (Nat.cast_succ i))
  intro i
  simpa using h i.val

theorem cycle_budget (f : ZMod n → ZMod n) (k : ℕ) :
    complete (edgeKernel (edges n f)) k ↔ n ≤ k := by
  rw [sharp (around n f), ZMod.card]

variable {n}

omit [NeZero n] in
theorem half_edge (ho : Odd n) (x : ZMod n) :
    -x = x ↔ x = 0 := by
  constructor
  · intro h
    have h2 : (2 : ZMod n) * x = 0 := by
      rw [two_mul]
      exact neg_eq_iff_add_eq_zero.mp h
    obtain ⟨k, hk⟩ := ho
    have hz : ((2 * k + 1 : ℕ) : ZMod n) * x = 0 := by
      rw [← hk, ZMod.natCast_self, zero_mul]
    push_cast at hz
    rw [add_mul, mul_comm 2, mul_assoc, h2, mul_zero, zero_add, one_mul] at hz
    exact hz
  · rintro rfl; exact neg_zero

theorem opposite_pair (he : Even n) :
    ∃ f : ZMod n → ZMod n, Function.Involutive f ∧ ∀ x, f x ≠ x := by
  obtain ⟨k, hk⟩ := he
  have hp : 0 < n := NeZero.pos _
  have hn : (k : ZMod n) ≠ 0 := by
    intro hz
    have h := congrArg ZMod.val hz
    rw [ZMod.val_natCast_of_lt (by omega : k < n), ZMod.val_zero] at h
    omega
  refine ⟨fun x => x + (k : ZMod n), ?_, ?_⟩
  · intro x
    change x + (k : ZMod n) + k = x
    rw [add_assoc, ← Nat.cast_add, ← hk, ZMod.natCast_self, add_zero]
  · exact fun x h => hn (add_left_cancel (h.trans (add_zero x).symm))

end EdgeCode
