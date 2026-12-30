import CubicBits.Upper

namespace CubicBits

/-- Kummer coordinates for multiplication by the inverse Galois generator. -/
def act (v : Nat) : Nat := (v >>> 1) ||| (((v ^^^ (v >>> 1)) &&& 1) <<< 2)

def evaluate (c v : Nat) : Nat :=
  (if c.testBit 0 then v else 0) ^^^ (if c.testBit 1 then act v else 0) ^^^
    (if c.testBit 2 then act (act v) else 0)

def orbit (v : Nat) : Nat → Nat
  | 0 => v
  | k+1 => act (orbit v k)

theorem powers :
    ∀ (k : Fin 28) (v : Fin 8),
    let j := 2^k.val%29
    let q := units.getD (min j (29-j)-1) 0
    evaluate q v.val = orbit v.val k.val := by decide +kernel

theorem faithful :
    ∀ a b v : Fin 8, v.val ≠ 0 →
    evaluate a.val v.val=evaluate b.val v.val → a.val=b.val := by
  decide +kernel

theorem bit_le (p v : Nat) : test p v ≤ 1 := Nat.and_le_right

theorem extra_lt {x : Row} (hx : admissible x) : extra x < 8 := by
  have h := approved_bits hx
  simp only [read_check,Bool.and_eq_true,beq_iff_eq] at h
  rw [← h.1.1.1.1]
  unfold bits
  have h1 := bit_le 10725 (plus x)
  have h2 := bit_le 5590 (plus x)
  have h3 := bit_le 13932 (plus x)
  omega

theorem artin_restore {x y : Row} (hx : admissible x) (hy : admissible y)
    (h : support x=support y) {v : Fin 8} (hv : v.val ≠ 0)
    (same : evaluate (extra x) v.val = evaluate (extra y) v.val) :
    oriented x y :=
  restore hx hy h (faithful ⟨extra x, extra_lt hx⟩ ⟨extra y, extra_lt hy⟩ v hv same)

end CubicBits
