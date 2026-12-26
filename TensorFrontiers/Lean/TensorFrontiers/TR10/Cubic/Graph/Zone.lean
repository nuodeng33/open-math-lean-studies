module

public import TensorFrontiers.TR10.Cubic.Graph.Rows

/-! Localization and the possible missing pair on a protected star. -/

@[expose] public section
set_option autoImplicit false
open Finset
open TensorFrontiers.TR10.Cubic.Normalize

namespace TensorFrontiers.TR10.Cubic.Graph

variable {n m : ℕ} [NeZero n]
  {F : Fin m → Fin 4 → Fin n} {inc : Fin n → List (Fin m)}
  {adj : Fin n → ℕ} {p : Fin m → Fin n → ℂ}
  {S : Finset (Fin m)} {N : Finset (Fin n)} {i : Fin n}

/-- Check only vertices within distance two. Further vertices have no
common neighbor and require no test. -/
def externalCheck (adj : Fin n → ℕ) (i : Fin n) : Bool :=
  (vertices n (adj i)).all (fun j =>
    walk (fun k =>
      ((adj i &&& bit k) == bit k) ||
        walk (n := n) (fun _ => true) 3 (adj i &&& adj k)
    ) 71 (adj j))

theorem external_spec
    (hp : ∀ t i, p t i ≠ 0 ↔ ∃ j, F t j = i)
    (hinc : ∀ i t, t ∈ inc i ↔ p t i ≠ 0)
    (ha : ∀ i, adjCheck F inc adj i = true)
    (hn : ∀ j, j ∈ N ↔ shares p i j)
    (hl : listedOK n (adj i) = true)
    (hc : externalCheck adj i = true) : External p N := by
  classical
  intro k hk
  have hN := vertices_spec hp hinc ha hn hl
  by_cases hz : (N.filter (shares p k)).Nonempty
  · obtain ⟨j,hj⟩ := hz
    have hj' := mem_filter.mp hj
    have hm : j ∈ vertices n (adj i) := List.mem_toFinset.mp (hN.symm ▸ hj'.1)
    have hkj : shares p j k := by
      obtain ⟨t, htk, htj⟩ := hj'.2
      exact ⟨t, htj, htk⟩
    have hbit : has (adj j) k := (shares_iff hp hinc ha _ _).mp hkj
    simp only [externalCheck, List.all_eq_true] at hc
    have he := walk_sound (hc j hm) hbit
    simp only [Bool.or_eq_true, beq_iff_eq, and_bit_iff] at he
    rcases he with h | h
    · exact (hk ((hn k).mpr ((shares_iff hp hinc ha _ _).mpr h))).elim
    · refine walk_bound h ?_
      intro v hv
      obtain ⟨hv1, hv2⟩ := mem_filter.mp hv
      exact has_and.mpr ⟨(shares_iff hp hinc ha _ _).mp ((hn v).mp hv1),
        (shares_iff hp hinc ha _ _).mp hv2⟩
  · rw [not_nonempty_iff_eq_empty.mp hz, card_empty]
    omega

/-- A missing pair jk at i must complete the designated core triple. -/
def gapCheck (F : Fin m → Fin 4 → Fin n) (inc : Fin n → List (Fin m))
    (adj : Fin n → ℕ) (i : Fin n) : Bool :=
  (vertices n (adj i)).all (fun j =>
    walk (fun k : Fin n =>
      decide (i.val < 12) && (j.val / 3 == i.val / 3) && (k.val / 3 == i.val / 3) &&
        !(i == j) && !(i == k) && !(j == k)
    ) 1 ((adj i &&& adj j) ^^^ pairMask F inc i j))

theorem gap_spec
    (hp : ∀ t i, p t i ≠ 0 ↔ ∃ j, F t j = i)
    (hinc : ∀ i t, t ∈ inc i ↔ p t i ≠ 0)
    (ha : ∀ i, adjCheck F inc adj i = true)
    (hs : ∀ t, t ∈ S ↔ p t i ≠ 0)
    (hn : ∀ j, j ∈ N ↔ shares p i j)
    (hl : listedOK n (adj i) = true)
    (hc : gapCheck F inc adj i = true) :
    ∀ j ∈ N, ∀ k ∈ N, shares p j k → ¬ pairedOn p S j k →
      i.val < 12 ∧ j.val / 3 = i.val / 3 ∧ k.val / 3 = i.val / 3 ∧
      i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  intro j hj k hk he hg
  have hN := vertices_spec hp hinc ha hn hl
  have hm : j ∈ vertices n (adj i) := List.mem_toFinset.mp (hN.symm ▸ hj)
  have hbit : has ((adj i &&& adj j) ^^^ pairMask F inc i j) k := by
    have hb : has (adj i &&& adj j) k :=
      has_and.mpr ⟨(shares_iff hp hinc ha _ _).mp ((hn k).mp hk),
        (shares_iff hp hinc ha _ _).mp he⟩
    have hn' : (pairMask F inc i j).testBit k.val = false :=
      Bool.eq_false_iff.mpr (mt (paired_iff hp hinc hs j k).mpr hg)
    unfold has at *
    simp [Nat.testBit_xor, hb, hn']
  simp only [gapCheck, List.all_eq_true] at hc
  have h := walk_sound (hc j hm) hbit
  simpa [and_assoc] using h

/-- The special vertices are 0 through 11 in four consecutive triples.
The full set of protected vertices is the interval 0 through 131. -/
def zoneCheck (adj : Fin n → ℕ) (i : Fin n) : Bool :=
  if i.val < 12 then
    (vertices n (adj i)).all fun j =>
      decide (j.val < 132) && (decide (12 ≤ j.val) || (j.val / 3 == i.val / 3))
  else true

theorem zone_spec
    (hp : ∀ t i, p t i ≠ 0 ↔ ∃ j, F t j = i)
    (hinc : ∀ i t, t ∈ inc i ↔ p t i ≠ 0)
    (ha : ∀ i, adjCheck F inc adj i = true)
    (hn : ∀ j, j ∈ N ↔ shares p i j)
    (hl : listedOK n (adj i) = true)
    (hc : zoneCheck adj i = true) (hi : i.val < 12) {j : Fin n} (hj : j ∈ N) :
    j.val < 132 ∧ (j.val < 12 → j.val / 3 = i.val / 3) := by
  have hN := vertices_spec hp hinc ha hn hl
  have hm : j ∈ vertices n (adj i) := List.mem_toFinset.mp (hN.symm ▸ hj)
  simp [zoneCheck, hi] at hc
  have hh := hc j hm
  omega

end TensorFrontiers.TR10.Cubic.Graph
