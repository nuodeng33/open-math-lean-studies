import EdgeCodeCycle

namespace EdgeCode

theorem matching (r : ℕ) [NeZero r] (he : Even r) :
    ∃ f : ZMod r → ZMod r, Function.Involutive f ∧ (∀ i, f i ≠ i) ∧
      ∀ k, complete (edgeKernel (edges r f)) k ↔ r ≤ k := by
  obtain ⟨f, hf, hn⟩ := opposite_pair he
  exact ⟨f, hf, hn, cycle_budget _ _⟩

theorem distinguished (r : ℕ) [NeZero r] (ho : Odd r) :
    ∃ f : ZMod r → ZMod r, Function.Involutive f ∧ (∀ i, f i = i ↔ i = 0) ∧
      linked (edges r f) 0 :=
  ⟨Neg.neg, neg_neg, half_edge ho, around r _⟩

variable {V : Type*} {E : V → V → Prop} {v : V}

def boundary (E : V → V → Prop) (v : V) (n : V → ℕ) (s : ℕ) :=
  parity n ∈ edgeKernel E ∧ parity n v = (s : Bit)

theorem bit_one {s : ℕ} (hs : Odd s) : (s : Bit) = 1 := by
  rcases hs with ⟨k, rfl⟩
  have ht : (2 : Bit) = 0 := by decide
  push_cast
  rw [ht, zero_mul, zero_add]

theorem occupied {s : ℕ} {n : V → ℕ} (g : linked E v) (h : boundary E v n s)
    (hs : Odd s) (i : V) : Odd (n i) := by
  have hi : ((n i : ℕ) : Bit) = ((1 : ℕ) : Bit) := by
    rw [Nat.cast_one]
    exact (propagation g h.1 i).trans (h.2.trans (bit_one hs))
  have hr := (ZMod.natCast_eq_natCast_iff' (n i) 1 2).mp hi
  exact ⟨n i / 2, by omega⟩

end EdgeCode
