import Recurrence
import Mathlib.Topology.Instances.Real.Lemmas

open Filter
open scoped Topology

namespace IE28

/-- If the scalar in the bordered determinant identity converges to the mark,
the identity eventually fails for positive scales. -/
theorem eventually_bordered_identity_fails {ι : Type*} {l : Filter ι}
    {u : ℝ} {v f : ℕ → ℝ} {η h y scalar : ι → ℝ}
    (hu : 0 < u) (hn : (Nat.factorial 11 : ℝ) * u^11 = 1)
    (hr : SatisfiesRecurrence u v f)
    (hη : ∀ᶠ i in l, 0 < η i) (hh : ∀ᶠ i in l, 0 < h i)
    (hs : Tendsto scalar l (𝓝 ((Nat.factorial 11 : ℝ) * u * f 10))) :
    ∀ᶠ i in l, y i ^ 12 ≠ η i * h i * scalar i := by
  have hneg := hs.eventually (eventually_lt_nhds (recurrence_mark_neg hu hn hr))
  filter_upwards [hη, hh, hneg] with i hiη hih his
  intro heq
  have hp : 0 ≤ y i ^ 12 := by positivity
  have hprod := mul_neg_of_pos_of_neg (mul_pos hiη hih) his
  rw [heq] at hp
  exact (not_lt_of_ge hp) hprod

/-- A family of positive candidate solutions cannot satisfy the identity at
every point of a nontrivial filter if its bordered scalar has this limit. -/
theorem no_bordered_family {ι : Type*} {l : Filter ι} [l.NeBot]
    {u : ℝ} {v f : ℕ → ℝ} {η h y scalar : ι → ℝ}
    (hu : 0 < u) (hn : (Nat.factorial 11 : ℝ) * u^11 = 1)
    (hr : SatisfiesRecurrence u v f)
    (hη : ∀ᶠ i in l, 0 < η i) (hh : ∀ᶠ i in l, 0 < h i)
    (hs : Tendsto scalar l (𝓝 ((Nat.factorial 11 : ℝ) * u * f 10)))
    (heq : ∀ᶠ i in l, y i ^ 12 = η i * h i * scalar i) : False := by
  have hfail := eventually_bordered_identity_fails (y := y) hu hn hr hη hh hs
  obtain ⟨i, hi, hne⟩ := (heq.and hfail).exists
  exact hne hi

end IE28

#print axioms IE28.eventually_bordered_identity_fails
#print axioms IE28.no_bordered_family
