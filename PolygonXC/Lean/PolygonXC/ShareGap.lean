module

public import PolygonXC.Patch
public import PolygonXC.ShareDictionary
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Slopes outside all blocks

Each side uses three columns per potential boundary block. For a given slope we activate
only the boundary nearest to it on that side. The empty side uses no columns.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace PolygonXC.Share

variable {I K U : Type} [LinearOrder I] [Fintype K] (p : Axis I)

private lemma nn3 {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ∀ j, 0 ≤ ![a, b, c] j := by
  intro j
  fin_cases j
  · exact ha
  · exact hb
  · exact hc

/-- Orient the abscissas and slopes by the sign ε. Each row occurs only on the side
where its oriented anchor slope is smaller than the given oriented slope. -/
private lemma half_dictionary (row : K × U → I) (a : K → I) (ε : ℝ)
    (hsign : ε = 1 ∨ ε = -1)
    (hdir : ∀ u i, ε * p.s (a u.1) ≤ ε * p.s (a i) →
      0 ≤ ε * (p.x (a i) - p.x (row u))) :
    ∃ D : Dictionary (K × U) (K × Fin 3), ∀ l : Lines p.x p.y,
      D.Represents (fun u ↦ if ε * p.s (a u.1) < ε * l.1.1 then
        lowerSlack p.x p.y (row u) l else 0) := by
  classical
  let s := fun i ↦ ε * p.s (a i)
  let A : K → Dictionary (K × U) (Fin 3) := fun i ↦
    { row := fun u ↦ if s u.1 ≤ s i then
        ![p.d (row u) (a i), ε * (p.x (a i) - p.x (row u)), 1] else 0
      nn := by
        intro u
        split
        · next h => exact nn3 (p.nn _ _) (hdir u i h) zero_le_one
        · exact fun _ ↦ le_rfl }
  refine ⟨Dictionary.family A, fun l ↦ ?_⟩
  let t := ε * l.1.1
  let B := Finset.univ.filter (fun i ↦ s i < t)
  have hmem (i : K) : i ∈ B ↔ s i < t := Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
  by_cases hB : B.Nonempty
  · obtain ⟨i, hi, hmax⟩ := B.exists_max_image s hB
    have hi' := (hmem i).mp hi
    have hcut (j : K) : s j < t ↔ s j ≤ s i :=
      ⟨fun hj ↦ hmax j ((hmem j).mpr hj), fun hj ↦ hj.trans_lt hi'⟩
    apply Dictionary.represents_family A i
    refine ⟨![1, t - s i, lowerSlack p.x p.y (a i) l],
      nn3 zero_le_one (sub_nonneg.mpr hi'.le) (l.2 _), fun u ↦ ?_⟩
    change (if s u.1 < t then lowerSlack p.x p.y (row u) l else 0) = _
    by_cases hj : s u.1 ≤ s i
    · simp [A, hj, (hcut u.1).mpr hj, Fin.sum_univ_three]
      unfold lowerSlack lineVal Axis.d t s
      rcases hsign with rfl | rfl <;> ring
    · simp [A, hj, mt (hcut u.1).mp hj]
  · have heq : (fun u : K × U ↦ if ε * p.s (a u.1) < ε * l.1.1 then
        lowerSlack p.x p.y (row u) l else 0) = 0 := by
      funext u
      exact ite_eq_right (fun h ↦ hB ⟨u.1, (hmem u.1).mpr h⟩)
    rw [heq]
    exact Dictionary.represents_zero _

/-- With no block containing the slope, every row belongs to exactly one of the two sides.
The two choices of orientation allow the same construction for both. -/
lemma gap_dictionary [LinearOrder K] (q : Frame I K) (row : K × U → I)
    (hr : ∀ u, q.Has u.1 (row u)) :
    ∃ D : Dictionary (K × U) ((K × Fin 3) ⊕ (K × Fin 3)), ∀ l : Lines p.x p.y,
      (¬ ∃ i, p.s (q.L i 2) ≤ l.1.1 ∧ l.1.1 ≤ p.s (q.R i 2)) →
      D.Represents (fun u ↦ lowerSlack p.x p.y (row u) l) := by
  have hright (u : K × U) (i : K)
      (h : 1 * p.s (q.R u.1 2) ≤ 1 * p.s (q.R i 2)) :
      0 ≤ 1 * (p.x (q.R i 2) - p.x (row u)) := by
    simp only [one_mul] at h ⊢
    exact sub_nonneg.mpr (p.mx.monotone ((hr u).2.trans (p.ms.le_iff_le.mp h)))
  have hleft (u : K × U) (i : K)
      (h : -1 * p.s (q.L u.1 2) ≤ -1 * p.s (q.L i 2)) :
      0 ≤ -1 * (p.x (q.L i 2) - p.x (row u)) := by
    simp only [neg_mul, one_mul, neg_le_neg_iff, neg_sub] at h ⊢
    exact sub_nonneg.mpr (p.mx.monotone ((p.ms.le_iff_le.mp h).trans (hr u).1))
  obtain ⟨A, hA⟩ := half_dictionary p row (fun i ↦ q.R i 2) 1 (.inl rfl) hright
  obtain ⟨B, hB⟩ := half_dictionary p row (fun i ↦ q.L i 2) (-1) (.inr rfl) hleft
  refine ⟨A.join B, fun l hgap ↦ ?_⟩
  have hsum := (hA l).join_add (hB l)
  simp only [one_mul, neg_mul, neg_lt_neg_iff] at hsum
  convert hsum using 1
  funext u
  have hblock := p.ms (q.strict u.1 2)
  by_cases h : p.s (q.R u.1 2) < l.1.1
  · simp [h, (hblock.trans h).not_gt]
  · have h' : l.1.1 < p.s (q.L u.1 2) :=
      lt_of_not_ge (fun hn ↦ hgap ⟨u.1, hn, le_of_not_gt h⟩)
    simp [h, h']

end PolygonXC.Share
