module

public import StructureCompetition.SevenMarks.Positions

/-!
# Canonical unordered square roots at finite positions

SEVEN-MARK-BOUND-CHECK.md §1. At a finite position the two orders
differ by negation of all four coordinates. At infinity the degree of
each arm fixes the order.
-/

@[expose] public section
namespace StructureCompetition.SevenMarks
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open StructureCompetition.SignedGluing
open scoped Polynomial
noncomputable section

def flip (z : Quad) : Quad := ⟨-z.a,-z.b,-z.c,-z.d⟩
def origin : Quad := ⟨0,0,0,0⟩
def oriented (z : Quad) :=
  0 < z.a ∨ z.a = 0 ∧ (0 < z.b ∨ z.b = 0 ∧ (0 < z.c ∨ z.c = 0 ∧ 0 ≤ z.d))

theorem quad_equal {z w : Quad} (ha : z.a = w.a) (hb : z.b = w.b)
    (hc : z.c = w.c) (hd : z.d = w.d) : z = w := by
  cases z
  cases w
  exact Quad.mk.injEq .. |>.mpr ⟨ha,hb,hc,hd⟩

theorem flip_square (s : Axes) (z : Quad) : Q s (flip z) = Q s z := by
  rw [six_Q,six_Q]
  simp [flip]

theorem flip_flip (z : Quad) : flip (flip z) = z := by
  simp [flip]

theorem oriented_or (z : Quad) : oriented z ∨ oriented (flip z) := by
  simp only [oriented,flip,neg_eq_zero,neg_nonneg,neg_pos]
  rcases lt_trichotomy z.a 0 with h|h|h
  · exact .inr (.inl h)
  · rcases lt_trichotomy z.b 0 with b|b|b
    · exact .inr (.inr ⟨h,.inl b⟩)
    · rcases lt_trichotomy z.c 0 with c|c|c
      · exact .inr (.inr ⟨h,.inr ⟨b,.inl c⟩⟩)
      · rcases le_total z.d 0 with d|d
        · exact .inr (.inr ⟨h,.inr ⟨b,.inr ⟨c,d⟩⟩⟩)
        exact .inl (.inr ⟨h,.inr ⟨b,.inr ⟨c,d⟩⟩⟩)
      exact .inl (.inr ⟨h,.inr ⟨b,.inl c⟩⟩)
    exact .inl (.inr ⟨h,.inl b⟩)
  exact .inl (.inl h)

theorem oriented_flip {z : Quad} (h : oriented z) (h' : oriented (flip z)) : z = flip z := by
  simp only [oriented,flip,neg_eq_zero,neg_nonneg,neg_pos] at h h'
  rcases h with a|⟨a,b|⟨b,c|⟨c,d⟩⟩⟩ <;>
    rcases h' with a'|⟨a',b'|⟨b',c'|⟨c',d'⟩⟩⟩ <;> try linarith
  apply quad_equal <;> simp [flip,a,b,c,le_antisymm d' d]

theorem oriented.nonnegative {z : Quad} (h : oriented z) : 0 ≤ z.a :=
  h.elim (fun h => h.le) (fun h => h.1.ge)

theorem oriented.next {z : Quad} (h : oriented z) (ha : z.a = 0) : 0 ≤ z.b := by
  rcases h with h|⟨_,h|h⟩
  · exact (h.ne' ha).elim
  · exact h.le
  exact h.1.ge

end
end StructureCompetition.SevenMarks
