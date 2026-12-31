import JetCostRows

namespace JetCost

/-- The two cohomology sequences compare a truncated complex to a quotient.
The intervening groups represent cohomology of the kernel. -/
structure Passage (V W L U : Type*) [AddCommGroup V] [AddCommGroup W]
    [AddCommGroup L] [AddCommGroup U] where
  compare : V →+ W
  rel : L →+ V
  obstruction : W →+ U
  toRel : ∀ v, compare v = 0 → ∃ l, rel l = v
  toGlobal : ∀ w, obstruction w = 0 → ∃ v, compare v = w

variable {V W L U : Type*} [AddCommGroup V] [AddCommGroup W]
    [AddCommGroup L] [AddCommGroup U]

/-- A nonzero class forces a nonzero entry of the filtered complex.
Both form and sheaf degree are retained. -/
def Corner (L : Type*) [Zero L] (n k : ℕ) : Prop :=
  ∀ z : L, z ≠ 0 → ∃ i j : ℕ, 2 ≤ i ∧ n ≤ j ∧ i+j=k

theorem no_corner {p k : ℕ} (bound : k ≤ 2*p+1) (van : Corner L (2*p) k)
    (z : L) : z = 0 := by
  by_contra hn
  obtain ⟨i,j,hi,hj,hk⟩ := van z hn
  exact (Nat.not_lt_of_ge (hk.le.trans bound)) (low_vanishing p j i hi hj)

variable {p : ℕ} (C : Passage V W L U)

theorem left_exact (lo : Corner L (2*p) (2*p)) : Function.Injective C.compare := by
  intro x y h
  obtain ⟨l,hl⟩ := C.toRel (x-y) (by rw [map_sub,h,sub_self])
  exact sub_eq_zero.mp (hl.symm.trans (by rw [no_corner (by omega) lo l,map_zero]))

theorem right_exact (hi : Corner U (2*p) (2*p+1)) : Function.Surjective C.compare :=
  fun w => C.toGlobal w (no_corner (Nat.le_refl _) hi _)

theorem unique_entry (lo : Corner L (2*p) (2*p))
    (hi : Corner U (2*p) (2*p+1)) (w : W) : ∃! v, C.compare v = w := by
  obtain ⟨v,hv⟩ := right_exact C hi w
  exact ⟨v,hv,fun _ hx => left_exact C lo (hx.trans hv.symm)⟩

variable {X Y : Type*}

/-- The same filtered representative works on every fibre, including
a marked point. The support statement is kept as a separate input. -/
theorem common_entry (lo : Corner L (2*p) (2*p)) (hi : Corner U (2*p) (2*p+1))
    (w : W) (f : V → X) (read : Y → X) (supp : X → Prop)
    (trace : ∀ v, C.compare v = w → supp (f v))
    (compat : ∀ v, C.compare v = w → ∀ t, f v = read t) :
    ∃! v, C.compare v = w ∧ supp (f v) ∧ ∀ t, f v = read t := by
  obtain ⟨v,hv,hu⟩ := unique_entry C lo hi w
  exact ⟨v,⟨hv,trace v hv,compat v hv⟩,fun x hx => hu x hx.1⟩

end JetCost
