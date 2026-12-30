import KSFinalDbSaturation

namespace KSFinal
namespace DoubleSource

open HodgeWidth UniversalSource AnySource

namespace Six

abbrev Axis := Fin 6
abbrev Row := Vec Axis

def Unit (z : ℤ) : Prop := z = 1 ∨ z = -1
def mark (z : ℤ) : ℤ := if z < 0 then -1 else 1
def query (x : Row) (a b c d e f : ℤ) : ℤ :=
  a*x 0 + b*x 1 + c*x 2 + d*x 3 + e*x 4 + f*x 5

/-- Doubled coordinates of a spin integral weight. The test against
every signed even row bounds the half-width; arbitrary central offsets
cancel on the opposite row. -/
def rows : Set Row := {x | Pure x ∧
  ∀ a b c d e f : ℤ, Unit a → Unit b → Unit c → Unit d → Unit e → Unit f →
    a*b*c*d*e*f = 1 → query x a b c d e f ≤ 2}

def mixed : Set Row := {x | x ∈ rows ∧ ∀ i, -1 ≤ x i ∧ x i ≤ 1}

theorem marked (z : ℤ) : Unit (mark z) ∧ mark z * z = |z| := by
  unfold mark Unit
  split
  · rename_i neg
    simp [abs_of_neg neg]
  rename_i h
  simp [abs_of_nonneg (le_of_not_gt h)]

theorem unit_mul {x y : ℤ} (p : Unit x) (q : Unit y) : Unit (x*y) := by
  rcases p with rfl|rfl <;> rcases q with rfl|rfl <;> norm_num [Unit]

theorem square {x : ℤ} (p : Unit x) : x*x=1 := by
  rcases p with rfl|rfl <;> norm_num

theorem four {x : Row} (p : x ∈ rows) :
    |x 0| + |x 1| + |x 2| + |x 3| ≤ 2 := by
  obtain ⟨a,ea⟩ := marked (x 0)
  obtain ⟨b,eb⟩ := marked (x 1)
  obtain ⟨c,ec⟩ := marked (x 2)
  obtain ⟨d,ed⟩ := marked (x 3)
  have u := unit_mul (unit_mul (unit_mul a b) c) d
  have v : Unit (-1) := .inr rfl
  have r := p.2 _ _ _ _ _ _ a b c d u (.inl rfl) (by rw [mul_one,square u])
  have s := p.2 _ _ _ _ _ _ a b c d (unit_mul u v) v
    (by rw [← mul_assoc,square u,one_mul,square v])
  simp only [query,ea,eb,ec,ed,mul_neg_one,neg_mul] at r s
  omega

theorem integral {x : Row} (p : x ∈ rows) (i : Axis) : x i % 2 = 0 := by
  have b := four p
  obtain ⟨k,h⟩ := p.1
  by_contra no
  have big (j : Axis) : 1 ≤ |x j| := by
    have nz : x j ≠ 0 := by have := h i; have := h j; omega
    exact Int.one_le_abs nz
  have := big 0
  have := big 1
  have := big 2
  have := big 3
  omega

theorem inactive {x : Row} (p : x ∈ mixed) : x = 0 := by
  funext i
  have := integral p.1 i
  have := p.2 i
  rw [Pi.zero_apply]
  omega

end Six

end DoubleSource
end KSFinal
