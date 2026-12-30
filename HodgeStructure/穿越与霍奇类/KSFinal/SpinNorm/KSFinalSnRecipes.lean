import KSFinalSnWords

namespace KSFinal
namespace SpinNorm

/-- A cost count. One unit buys a balanced quartet. The two support masks
refer to the fixed input variety, including intermediate labels. -/
inductive Paid : Mask → Mask → ℤ → Bag → Bag → Prop
  | zero (S T : Mask) : Paid S T 0 0 0
  | tile {S T : Mask} {x y : Bag} (sx : Supported S x) (sy : Supported T y)
      (h : Tile x y) : Paid S T 1 x y
  | add {S T : Mask} {k l : ℤ} {x y a b : Bag}
      (p : Paid S T k x y) (q : Paid S T l a b) : Paid S T (k+l) (x+a) (y+b)
  | neg {S T : Mask} {k : ℤ} {x y : Bag} (p : Paid S T k x y) :
      Paid S T k (-x) (-y)
  | dual {S T : Mask} {k : ℤ} {x y : Bag} (p : Paid S T k x y) :
      Paid T S k (-y) (-x)

/-- With products alone all sums must be conformal. The parameter is the
largest allowed cohomological degree, not a count of generators. -/
inductive Cup (cap : ℤ) : Bag → Bag → Prop
  | zero : Cup cap 0 0
  | atom {d : ℤ} {x y : Bag} (h : Tied d x y) (len : mass x + mass y ≤ cap) :
      Cup cap x y
  | add {x y a b : Bag} (p : Cup cap x y) (q : Cup cap a b)
      (u : mass (x+a) = mass x + mass a) (v : mass (y+b) = mass y + mass b) :
      Cup cap (x+a) (y+b)
  | neg {x y : Bag} (p : Cup cap x y) : Cup cap (-x) (-y)
  | dual {x y : Bag} (p : Cup cap x y) : Cup cap (-y) (-x)

theorem Paid.lower {S T : Mask} {k : ℤ} {x y : Bag} (p : Paid S T k x y) :
    mass x ≤ 2*k ∧ mass y ≤ 2*k := by
  induction p with
  | zero => simp
  | tile _ _ h => rw [h.1, h.2.1]; omega
  | @add _ _ k l x y a b _ _ ih jh =>
    constructor
    · linarith [mass_add_le x a]
    · linarith [mass_add_le y b]
  | neg _ ih => simpa using ih
  | dual _ ih => simpa using ih.symm

def Tight (S T : Mask) (x y : Bag) : Prop :=
  (∃ k : ℤ, Paid S T k x y ∧ 2*k = width x y) ∧ Cup 6 x y

theorem Tight.neg {S T : Mask} {x y : Bag} (p : Tight S T x y) :
    Tight S T (-x) (-y) := by
  obtain ⟨⟨k,h,e⟩,c⟩ := p
  exact ⟨⟨k, h.neg, by simpa [width] using e⟩, c.neg⟩

theorem Tight.dual {S T : Mask} {x y : Bag} (p : Tight S T x y) :
    Tight T S (-y) (-x) := by
  obtain ⟨⟨k,h,e⟩,c⟩ := p
  refine ⟨⟨k, h.dual, ?_⟩, c.dual⟩
  simp [width, max_comm, e]

theorem Tight.extend {S T : Mask} {x y a b : Bag} (ht : Tile a b)
    (sx : Supported S x) (sy : Supported T y) (hx : Fits a x) (hy : Fits b y)
    (p : Tight S T (x-a) (y-b)) : Tight S T x y := by
  obtain ⟨⟨k,h,e⟩,c⟩ := p
  have t := Paid.tile (hx.support sx).1 (hy.support sy).1 ht
  obtain ⟨mx, my, d, hd⟩ := ht
  constructor
  · refine ⟨k+1, by simpa using h.add t, ?_⟩
    unfold width at e ⊢
    have := hx.mass_eq
    have := hy.mass_eq
    omega
  · have p' := c.add (Cup.atom hd (by omega)) (by simpa [add_comm] using hx.mass_eq)
      (by simpa [add_comm] using hy.mass_eq)
    simpa using p'

end SpinNorm
end KSFinal
