module

public import PolygonXC.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp

/-!
# Removing redundant rows

A row above a chord of two other rows can be restored from those rows and a vertical
offset. All offsets use one common coordinate, even if many rows are removed in succession.
The argument also handles coincident abscissas.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace PolygonXC

variable {I : Type} {x y : I → ℝ} {s : Finset I}

/-- Some row is a convex combination of two remaining rows plus an upward displacement,
as measured simultaneously by every lower supporting line. -/
private def Removable (x y : I → ℝ) (s : Finset I) : Prop :=
  ∃ j ∈ s, ∃ i ∈ s, ∃ k ∈ s, i ≠ j ∧ k ≠ j ∧
    ∃ a b d : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ d ∧
      ∀ l, lineVal x y j l = d + a * lineVal x y i l + b * lineVal x y k l

private lemma remove_vertical {i j : I} (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j)
    (hx : x i = x j) (hy : y i ≤ y j) : Removable x y s := by
  refine ⟨j, hj, i, hi, i, hi, hne, hne, 1, 0, y j - y i,
    zero_le_one, le_rfl, sub_nonneg.mpr hy, fun l ↦ ?_⟩
  unfold lineVal
  rw [hx]
  ring

private lemma remove_middle {i j k : I} (hi : i ∈ s) (hj : j ∈ s) (hk : k ∈ s)
    (hij : x i < x j) (hjk : x j < x k)
    (hbad : (y k - y j) * (x j - x i) ≤ (y j - y i) * (x k - x j)) :
    Removable x y s := by
  have hpos := sub_pos.mpr (hij.trans hjk)
  refine ⟨j, hj, i, hi, k, hk, ne_of_apply_ne x hij.ne, ne_of_apply_ne x hjk.ne',
    (x k - x j) / (x k - x i), (x j - x i) / (x k - x i),
    ((y j - y i) * (x k - x j) - (y k - y j) * (x j - x i)) / (x k - x i),
    (div_pos (sub_pos.mpr hjk) hpos).le, (div_pos (sub_pos.mpr hij) hpos).le,
    div_nonneg (sub_nonneg.mpr hbad) hpos.le, fun l ↦ ?_⟩
  unfold lineVal
  field_simp
  ring

private lemma chain_of_irredundant (hs : ¬ Removable x y s) :
    ∃ (m : ℕ) (f : Fin m → I), m ≤ s.card ∧ (∀ i ∈ s, ∃ k, f k = i) ∧
      Chain (x ∘ f) (y ∘ f) := by
  classical
  have hinj : ∀ i ∈ s, ∀ j ∈ s, x i = x j → i = j := by
    intro i hi j hj hx
    by_contra hne
    rcases le_total (y i) (y j) with hy | hy
    · exact hs (remove_vertical hi hj hne hx hy)
    · exact hs (remove_vertical hj hi (Ne.symm hne) hx.symm hy)
  let t := s.image x
  let g := t.orderEmbOfFin rfl
  have hg : ∀ k, ∃ i ∈ s, x i = g k :=
    fun k ↦ Finset.mem_image.mp (t.orderEmbOfFin_mem rfl k)
  choose f hf hxf using hg
  have hmono : StrictMono (x ∘ f) := by
    have heq : x ∘ f = g := funext hxf
    rw [heq]
    exact g.strictMono
  refine ⟨t.card, f, Finset.card_image_le, ?_, hmono, ?_⟩
  · intro i hi
    have hmem : x i ∈ Set.range g := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_image_of_mem x hi
    obtain ⟨k, hk⟩ := hmem
    exact ⟨k, hinj _ (hf k) i hi ((hxf k).trans hk)⟩
  · intro i j k hij hjk
    by_contra! hbad
    exact hs (remove_middle (hf i) (hf j) (hf k) (hmono hij) (hmono hjk) hbad)

/-- A representation on a subset of the rows with one shared offset coefficient. -/
private def OffsetWidth (x y : I → ℝ) (s : Finset I) (r : ℕ) : Prop :=
  ∃ (U : I → Fin r → ℝ) (D : I → ℝ), (∀ i ∈ s, 0 ≤ D i ∧ ∀ k, 0 ≤ U i k) ∧
    ∀ l : Lines x y, ∃ c : Fin r → ℝ, (∀ k, 0 ≤ c k) ∧
      ∀ i ∈ s, lowerSlack x y i l = D i + ∑ k, U i k * c k

private lemma offset_of_chain {C : ℝ} (hC : 0 < C) (h : ChainBound C)
    (hs : ¬ Removable x y s) :
    ∃ r : ℕ, (r : ℝ) ≤ C * Real.sqrt s.card ∧ OffsetWidth x y s r := by
  classical
  obtain ⟨m, f, hm, hf, hchain⟩ := chain_of_irredundant hs
  obtain ⟨r, hr, U, hU, hc⟩ := h m (x ∘ f) (y ∘ f) hchain
  choose g hg using hf
  refine ⟨r, hr.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hm)) hC.le),
    fun i ↦ if hi : i ∈ s then U (g i hi) else 0, fun _ ↦ 0, ?_, ?_⟩
  · intro i hi
    simp only [dite_eq_left hi]
    exact ⟨le_rfl, hU _⟩
  · intro l
    obtain ⟨c, hnn, heq⟩ := hc ⟨l.1, fun k ↦ l.2 (f k)⟩
    refine ⟨c, hnn, fun i hi ↦ ?_⟩
    simp only [zero_add, dite_eq_left hi]
    rw [← heq (g i hi)]
    simp only [lowerSlack, lineVal, Function.comp_apply, hg i hi]

private lemma offset_restore [DecidableEq I] {r : ℕ} {i j k : I}
    (hi : i ∈ s.erase j) (hk : k ∈ s.erase j)
    {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (heq : ∀ l, lineVal x y j l = d + a * lineVal x y i l + b * lineVal x y k l)
    (h : OffsetWidth x y (s.erase j) r) : OffsetWidth x y s r := by
  obtain ⟨U, D, hnn, hcol⟩ := h
  refine ⟨fun t q ↦ if t = j then a * U i q + b * U k q else U t q,
    fun t ↦ if t = j then d + a * D i + b * D k else D t, ?_, ?_⟩
  · intro t ht
    by_cases hcase : t = j
    · simp only [ite_eq_left hcase]
      obtain ⟨hDi, hUi⟩ := hnn i hi
      obtain ⟨hDk, hUk⟩ := hnn k hk
      exact ⟨add_nonneg (add_nonneg hd (mul_nonneg ha hDi)) (mul_nonneg hb hDk),
        fun q ↦ add_nonneg (mul_nonneg ha (hUi q)) (mul_nonneg hb (hUk q))⟩
    · simp only [ite_eq_right hcase]
      exact hnn t (Finset.mem_erase.mpr ⟨hcase, ht⟩)
  · intro l
    obtain ⟨c, hc, hrep⟩ := hcol l
    refine ⟨c, hc, fun t ht ↦ ?_⟩
    by_cases hcase : t = j
    · subst t
      have hrow : lowerSlack x y j l =
          d + a * lowerSlack x y i l + b * lowerSlack x y k l := heq l.1
      simp only [ite_true, hrow, hrep i hi, hrep k hk, add_mul, Finset.sum_add_distrib,
        mul_assoc, ← Finset.mul_sum]
      ring
    · simp only [ite_eq_right hcase]
      exact hrep t (Finset.mem_erase.mpr ⟨hcase, ht⟩)

private lemma offset_of_finite {C : ℝ} (hC : 0 < C) (h : ChainBound C)
    (x y : I → ℝ) (s : Finset I) :
    ∃ r : ℕ, (r : ℝ) ≤ C * Real.sqrt s.card ∧ OffsetWidth x y s r := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : Removable x y s
    · obtain ⟨j, hj, i, hi, k, hk, hij, hkj, a, b, d, ha, hb, hd, heq⟩ := hs
      obtain ⟨r, hr, hw⟩ := ih (s.erase j) (Finset.erase_ssubset hj)
      have hcard := Finset.card_le_card (Finset.erase_subset j s)
      exact ⟨r, hr.trans (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (by exact_mod_cast hcard)) hC.le),
        offset_restore (Finset.mem_erase.mpr ⟨hij, hi⟩) (Finset.mem_erase.mpr ⟨hkj, hk⟩)
          ha hb hd heq hw⟩
    · exact offset_of_chain hC h hs

/-- The strict-chain hypothesis gives a width bound for the lower slacks of any finite list
of points, at the cost of just one extra coordinate. -/
theorem lowerWidth_of_chainBound {C : ℝ} (hC : 0 < C) (h : ChainBound C)
    {n : ℕ} (x y : Fin n → ℝ) :
    ∃ r : ℕ, (r : ℝ) ≤ C * Real.sqrt n ∧ Width (lowerSlack x y) (r + 1) := by
  obtain ⟨r, hr, U, D, hnn, hcol⟩ := offset_of_finite hC h x y Finset.univ
  refine ⟨r, by simpa using hr, fun i ↦ Fin.cons (D i) (U i), ?_, ?_⟩
  · intro i q
    obtain ⟨hd, hu⟩ := hnn i (Finset.mem_univ i)
    exact Fin.cases hd hu q
  · intro l
    obtain ⟨c, hc, heq⟩ := hcol l
    refine ⟨Fin.cons 1 c, fun q ↦ Fin.cases zero_le_one hc q, fun i ↦ ?_⟩
    simpa only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_one]
      using heq i (Finset.mem_univ i)

end PolygonXC
