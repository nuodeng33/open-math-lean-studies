import VolumeWreathFloor

/-! Conjugation as an involution on a bihomogeneous basis. It acts on
multiplicity vectors by reindexing. A fixed word need only be indexed
by a fixed vector of multiplicities, not by fixed letters. -/
noncomputable section
namespace VolumeWreath.Palette

structure RealForm (p : Palette) where
  flip : p.A ≃ p.A
  square : ∀ x, flip (flip x) = x
  part : p.A → ℕ
  sum : ∀ x, p.grade x = part x + part (flip x)

namespace RealForm

variable {p : Palette} (c : p.RealForm) {k : ℕ}

theorem grade (x : p.A) : p.grade (c.flip x) = p.grade x := by
  rw [c.sum (c.flip x), c.square, c.sum x, Nat.add_comm]

def reflect (w : p.Word k) : p.Word k := by
  refine ⟨fun x => count w (c.flip x), ?_, ?_⟩
  · exact (Equiv.sum_comp c.flip (count w)).trans (size w)
  intro x h
  exact simple w (c.flip x) (by rw [c.grade, h])

theorem reindex (w : p.Word k) (x : p.A) :
    count (c.reflect w) x = count w (c.flip x) := rfl

theorem twice (w : p.Word k) : c.reflect (c.reflect w) = w := by
  apply ext_count
  intro x
  rw [c.reindex, c.reindex, c.square]

def half (w : p.Word k) : ℕ := ∑ x, count w x * c.part x

theorem split_weight (w : p.Word k) :
    weight w = c.half w + c.half (c.reflect w) := by
  have he := Equiv.sum_comp c.flip (fun x => count (c.reflect w) x * c.part x)
  unfold weight half
  rw [← he, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [c.reindex, c.square, c.sum, Nat.mul_add]

def step : p.step.RealForm where
  flip := ⟨c.reflect, c.reflect, c.twice, c.twice⟩
  square := c.twice
  part := c.half
  sum := c.split_weight

theorem floor_fixed : c.reflect p.volume = p.volume := by
  apply ext_count
  intro x
  rw [c.reindex]
  change p.low (c.flip x) = p.low x
  rw [low, c.grade, low]

include c in
theorem even : p.r * p.a % 2 = 0 := by
  rw [← volume_weight, c.split_weight, c.floor_fixed]
  omega

include c in
theorem parity : p.step.a % 2 = (p.a + 1) % 2 := by
  have h := c.even
  change ((p.r+1)*p.a+1) % 2 = _
  rw [Nat.add_mul, one_mul]
  omega

end RealForm
end VolumeWreath.Palette
