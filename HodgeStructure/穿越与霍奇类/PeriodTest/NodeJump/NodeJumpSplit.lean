import NodeJumpSpan

/-! Splitting the two sides of the Lie algebra without using an ideal classification. -/

namespace NodeJump
variable {A G K : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
    [AddCommGroup G] [Field K] [CharZero K]

def Full (R : Pairs (Slot A) K) : Prop :=
  ∀ x y, (∑ i : Slot A, x (i,i)) = 0 → (∑ i : Slot A, y (i,i)) = 0 → R x y

variable {b : (Slot A → ℤ) →+ G} {ρ : G → K}
    {R : Pairs (Slot A) K}

omit [CharZero K] in
theorem paired (h : Joint R (ratio b ρ) (ratio b ρ))
    (hl : ContainsSL (core R)) (hr : ContainsSL (core (swap R))) : Full R := by
  intro x y hx hy
  have xl : R x 0 := span (core_lin h) h.origin hl hx
  have yr : R 0 y := span (core_lin (reverse h)) h.origin hr hy
  have e := h.sub xl (h.scalar yr (-1))
  have ex : (fun p => x p - -1 * (0 : Tables (Slot A) K) p) = x := by ext; simp
  have ey : (fun p => (0 : Tables (Slot A) K) p - -1 * y p) = y := by ext; simp
  rw [ex,ey] at e
  exact e

theorem from_one (hb : Complete b) (hr : Faithful ρ)
    (h : Joint R (ratio b ρ) (ratio b ρ))
    (h1 : ContainsSL (side R)) (h2 : ContainsSL (side (swap R)))
    (hn : ¬ IsZero (core R)) : Full R := by
  have hl := fill_ideal hb hr h1 (core_absorb h) (core_tr h)
    (core_lin h) (core_stable h) hn
  apply paired h hl
  apply other (reverse h) h2
  exact fun _ hx => span (core_lin h) h.origin hl (h.tr _ hx)

theorem split_lie (hb : Complete b) (hr : Faithful ρ)
    (h : Joint R (ratio b ρ) (ratio b ρ))
    (h1 : NoBlock (side R)) (h2 : NoBlock (side (swap R)))
    (hn : ¬ (IsZero (core R) ∧ IsZero (core (swap R)))) : Full R := by
  have hl := isolated_sl hb hr (side_lin h) (side_stable h) (side_closed h) h1
  have hh := reverse h
  have ht := isolated_sl hb hr (side_lin hh) (side_stable hh) (side_closed hh) h2
  by_cases he : IsZero (core R)
  · have e := from_one hb hr hh ht hl (fun hz => hn ⟨he,hz⟩)
    exact fun x y hx hy => e y x hy hx
  exact from_one hb hr h hl ht he

end NodeJump
