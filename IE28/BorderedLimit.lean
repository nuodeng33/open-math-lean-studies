import Recurrence
import Mathlib.Topology.Instances.Real.Lemmas

open Filter
open scoped Topology

namespace IE28

/-- The parity obstruction in (6), independent of either limiting argument. -/
private theorem bordered_ne {η h s y : ℝ} (he : 0 < η) (hh : 0 < h) (hs : s < 0) :
    y ^ 12 ≠ η * h * s :=
  ne_of_gt (lt_of_lt_of_le (mul_neg_of_pos_of_neg (mul_pos he hh) hs)
    (by positivity : 0 ≤ y ^ 12))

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
  exact bordered_ne hiη hih his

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

/-- Retain the order of the two limits. At each fixed cluster, a putative
sequence of solutions may have its own nontrivial indexing filter. -/
theorem two_scale_exclusion {α β : Type*} {l : Filter α} {k : Filter β} [k.NeBot]
    {u : ℝ} {v f : ℕ → ℝ} {U : α → ℝ}
    (hu : 0 < u) (hn : (Nat.factorial 11 : ℝ) * u^11 = 1)
    (hr : SatisfiesRecurrence u v f)
    (hU : Tendsto U l (𝓝 ((Nat.factorial 11 : ℝ) * u * f 10))) :
    ∀ᶠ a in l, ¬ ∃ η h y s : β → ℝ, Tendsto s k (𝓝 (U a)) ∧
      (∀ᶠ i in k, 0 < η i ∧ 0 < h i ∧ y i ^ 12 = η i * h i * s i) := by
  filter_upwards [hU.eventually (eventually_lt_nhds (recurrence_mark_neg hu hn hr))]
    with a ha
  rintro ⟨η, h, y, s, hs, he⟩
  obtain ⟨i, ⟨hi, hj, eq⟩, hneg⟩ := (he.and (hs.eventually (eventually_lt_nhds ha))).exists
  exact bordered_ne hi hj hneg eq

end IE28

#print axioms IE28.eventually_bordered_identity_fails
#print axioms IE28.no_bordered_family
#print axioms IE28.two_scale_exclusion
