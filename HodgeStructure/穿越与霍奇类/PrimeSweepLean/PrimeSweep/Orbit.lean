/-! Conjugating a permutation by a translation and projecting a relation. -/
namespace PrimeSweep
variable {R I : Type} [Lean.Grind.Field R]

def difference (s : I → I) (t : I → R) (j : I) := t (s j)-t j

theorem at_swapped (s : I → I) (t : I → R) (j k : I)
    (h : s j=k) : difference s t j=t k-t j := by
  simp [difference,h]

theorem at_fixed (s : I → I) (t : I → R) (i : I)
    (h : s i=i) : difference s t i=0 := by
  simp only [difference,h]
  grind

theorem commutator (s : I → I) (t : I → R) (j k : I)
    (h : s j=k) (ne : t k ≠ t j) :
    difference s t j ≠ 0 ∧ ∀ i, s i=i → difference s t i=0 := by
  rw [at_swapped s t j k h]
  exact ⟨by grind,fun i h => at_fixed s t i h⟩

theorem proper_phase (z w c : R) (hz : z ≠ 1)
    (h : w+c=0) (g : z*w+c=0) : w=0 := by grind

theorem every_lift (z w c : R) (hz : z ≠ 1)
    (h : w+c=0) (g : z*w+c=0) : ∀ t : R, t*w=0 := by
  have h0 := proper_phase z w c hz h g
  intro t
  grind

theorem zero_difference (z w c y d : R) (hz : z ≠ 1)
    (h : w+c=0) (g : z*w+c=0) (u : y+d=0) (v : z*y+d=0) :
    ∀ a b : R, a*w-b*y=0 := by
  intro a b
  rw [every_lift z w c hz h g a,every_lift z y d hz u v b]
  grind

end PrimeSweep
