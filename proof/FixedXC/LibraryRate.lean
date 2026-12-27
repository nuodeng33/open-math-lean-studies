module

public import FixedXC.LibraryNet
public import FixedXC.LibraryPacking

/-! Matching rates of approximation by finite nonnegative dictionaries. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC

open PolygonXC.Dictionary StructureCompetition Set

namespace Library

variable {n s w : ℕ} {K : Set (Fin n → ℝ)}

def netConstant (n s w : ℕ) : ℝ :=
  (max n 1 : ℕ) ^ (s-1) * (((s-w : ℕ):ℝ)+1) * (3 * (((s-w : ℕ):ℝ)+1)) ^ (s-w)

theorem packing_upper (hc : IsCompact K) (hn : K.Nonempty) (hb : ∀ x ∈ K, Conic.Box x)
    (hr : Set.finrank ℝ K ≤ s) (hw : 1 ≤ w) (hs : w < s)
    (j : ℕ) (hj : 1 ≤ j) :
    (j:ℝ) * (error K w j)^(s-w) ≤ netConstant n s w := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw)
  have he : s = k+(s-(k+1)+1) := by omega
  have h := Rounding.upper hc hn hb (hr.trans he.le) (Nat.sub_pos_of_lt hs) hj
  simpa only [netConstant,Rounding.factor,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,
    Nat.cast_one,show k+(s-(k+1)) = s-1 by omega] using h

/-- Sharp metric decay for every compact convex set in the cube.
The dimension is that of its linear span, including when its affine hull
does not contain the origin. The norm is the coordinate supremum norm. -/
theorem sharp_decay (hc : IsCompact K) (hn : K.Nonempty) (hv : Convex ℝ K)
    (hb : ∀ x ∈ K, Conic.Box x) (hr : Set.finrank ℝ K = s) (hw : 1 ≤ w) (hs : w < s) :
    ∃ c : ℝ, 0 < c ∧ ∀ j : ℕ, 1 ≤ j →
      c ≤ (j : ℝ) * (error K w j)^(s-w) ∧
      (j : ℝ) * (error K w j)^(s-w) ≤ netConstant n s w := by
  obtain ⟨c,hc',h⟩ := packing_lower hc hn hv hr hs
  exact ⟨c,hc',fun j hj => ⟨h j hj,packing_upper hc hn hb hr.le hw hs j hj⟩⟩

end Library

end FixedXC
