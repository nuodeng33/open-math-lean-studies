module

public import PolygonXC.LowerMenuField
public import PolygonXC.Stability

/-!
# Generic lower examples for rank-three menus

Each dictionary serving a class of columns must account for both independent planar
coordinates of every sample in the class. The same bounded matrix works for all menu
sizes and all widths. The number of rows is twice the number of columns.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace PolygonXC.Dictionary

open StructureCompetition

variable {m r j : ℕ}

namespace PairedSupports

variable (q : PairedSupports m)

/-- A single dictionary and arbitrary readout vectors for its assigned columns. -/
lemma class_bound (D : Dict (2 * m) r) (F : Finset (Fin m))
    (ha : ∀ i ∈ F, ∃ a : Coef r, readout D a = columns q.matrix i) :
    8 * F.card ≤ (r + 3) ^ 2 := by
  obtain ⟨d, g, hd, hmem⟩ := q.dictionary_field D
  let K := IntermediateField.adjoin ℚ (Set.range g)
  let f : ↥F × Fin 2 → Fin m × Fin 2 := fun v ↦ (v.1.val, v.2)
  have hinj : Function.Injective f := fun _ _ h ↦
    Prod.ext (Subtype.ext (Prod.ext_iff.mp h).1) (Prod.ext_iff.mp h).2
  let e := (Fintype.equivFin (↥F × Fin 2)).symm
  have hi := q.independent.comp (f ∘ e) (hinj.comp e.injective)
  have hcount : Fintype.card (↥F × Fin 2) ≤ Fintype.card (Fin d) := by
    apply Lower.card_le_generators hi g
    intro i
    obtain ⟨a, h⟩ := ha _ (e i).1.property
    exact isAlgebraic_algebraMap (A := ℝ) (⟨_, hmem _ a h (e i).2⟩ : K)
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Fintype.card_fin] at hcount
  omega

/-- Sum the single-dictionary obstruction over the assignment made by an exact menu. -/
theorem menu_lower [NeZero m] (hj : 1 ≤ j) (h : menuValue q.matrix r j = 0) :
    8 * m ≤ j * (r + 3) ^ 2 := by
  obtain ⟨D, σ, a, ha⟩ := outputs_mem.mp ((menuValue_zero_iff _ _ hj).mp h)
  have hclass (z : Fin j) :
      8 * (Finset.univ.filter (fun i ↦ σ i = z)).card ≤ (r + 3) ^ 2 := by
    refine q.class_bound (D z) _ (fun i hi ↦ ⟨a i, ?_⟩)
    have he := (Finset.mem_filter.mp hi).2
    rw [← he]
    exact ha i
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun z _ ↦ hclass z)
  rw [← Finset.mul_sum, Finset.sum_card_fiberwise_eq_card_filter] at hsum
  simpa using hsum

end PairedSupports

/-- A single matrix of shape `2m × m`, for every width and every positive menu size. -/
theorem generic_menu_lower_exists (m : ℕ) (hm : 0 < m) :
    ∃ A : Matrix (Fin (2 * m)) (Fin m) ℝ,
      (∀ i l, 0 ≤ A i l ∧ A i l ≤ 1) ∧ A.rank ≤ 3 ∧
      ∀ r j : ℕ, 1 ≤ j → menuValue A r j = 0 → 8 * m ≤ j * (r + 3) ^ 2 := by
  let _ : NeZero m := ⟨hm.ne'⟩
  obtain ⟨q⟩ := PairedSupports.exists_of_size m
  exact ⟨q.matrix, q.bounds, q.rank_le, fun _ _ ↦ q.menu_lower⟩

theorem generic_necessary [NeZero m] (hj : 1 ≤ j) (h : Universal m r j) :
    8 * m ≤ j * (r + 3) ^ 2 := by
  obtain ⟨A, hb, hr, hl⟩ := generic_menu_lower_exists m (NeZero.pos m)
  exact hl r j hj (h _ (Nat.mul_pos (by decide) (NeZero.pos m)) A hb hr)

/-- Positive competition gaps and their stability for the same family of examples. -/
theorem generic_obstruction (m : ℕ) (hm : 0 < m) :
    ∃ A : Matrix (Fin (2 * m)) (Fin m) ℝ,
      (∀ i l, 0 ≤ A i l ∧ A i l ≤ 1) ∧ A.rank ≤ 3 ∧
      ∀ r j : ℕ, 1 ≤ r → 1 ≤ j → j * (r + 3) ^ 2 < 8 * m →
        adaptive A r = 0 ∧ 0 < menuValue A r j ∧
        ∃ δ : ℝ, 0 < δ ∧ ∀ B : Fin (2 * m) → Fin m → ℝ, (∀ i l, |A i l - B i l| ≤ δ) →
          adaptive B r + δ ≤ menuValue B r j ∧
          δ ≤ Gamma (strategy (n := 2 * m) (r := r)) (Set.range (columns B)) := by
  let _ : NeZero m := ⟨hm.ne'⟩
  obtain ⟨A, hb, hrank, hl⟩ := generic_menu_lower_exists m hm
  refine ⟨A, hb, hrank, fun r j hr hj hsmall ↦ ?_⟩
  have hz := adaptive_zero A hb hr
  have hnn := hz.symm.trans_le (adaptive_le A r hj)
  have hpos : 0 < menuValue A r j :=
    lt_of_le_of_ne hnn (fun h ↦ hsmall.not_ge (hl r j hj h.symm))
  exact ⟨hz, hpos, robust A hb hr hj hpos⟩

end PolygonXC.Dictionary
