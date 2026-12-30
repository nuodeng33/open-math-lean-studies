module

public import LogRank.LayersBasis
public import LogRank.RowCodes

/-! A Boolean row indicator is a sum of products in two successive
homogeneous sign spaces. This accounts for possible opposite rows. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Rigid

open Finset Matrix Module Halo
open scoped Classical

variable {X Y : Type} {f : X → Y → Bool} {d : ℕ}

theorem first_layer [Fintype Y] (f : X → Y → Bool) :
    finrank ℝ (degree f 1) = (Paths.signed f).rank := by
  rw [← Matrix.finrank_span_range_col]
  suffices he : degree f 1 = Submodule.span ℝ (Set.range (Paths.signed f).col) by rw [he]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨w, rfl⟩
    apply Submodule.subset_span
    refine ⟨w 0, ?_⟩
    ext x
    simp only [Matrix.col_apply, Fin.prod_univ_one]
  · apply Submodule.span_le.mpr
    rintro _ ⟨y, rfl⟩
    apply Submodule.subset_span
    refine ⟨fun _ => y, ?_⟩
    ext x
    simp only [Matrix.col_apply, Fin.prod_univ_one]

private def test (f : X → Y → Bool) (a : Y → Bool) (S : Finset Y) : X → ℝ :=
  fun i => ∏ y ∈ S, if f i y = a y then 1 else 0

private theorem test_step (f : X → Y → Bool) (a : Y → Bool) {S : Finset Y} {y : Y}
    (hy : y ∉ S) :
    test f a (insert y S) = (2 : ℝ)⁻¹ • test f a S +
      ((if a y then -1 else 1 : ℝ) / 2) • (test f a S * (Paths.signed f).col y) := by
  ext i
  cases ha : a y <;> cases hf : f i y <;> simp [test, prod_insert hy, Paths.signed, ha, hf] <;> ring

private theorem test_mem [Nonempty Y] (f : X → Y → Bool) (a : Y → Bool) (S : Finset Y) :
    test f a S ∈ degree f S.card ⊔ degree f (S.card + 1) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [card_empty, show test f a ∅ = 1 by ext; simp [test]]
    exact Submodule.mem_sup_left (degree_zero f)
  | @insert y S hy ih =>
    rw [test_step f a hy, card_insert_of_notMem hy]
    obtain ⟨u, hu, v, hv, he⟩ := Submodule.mem_sup.mp ih
    rw [← he, add_mul]
    apply Submodule.add_mem
    · apply Submodule.smul_mem
      exact Submodule.add_mem _ (Submodule.mem_sup_right (degree_raise hu))
        (Submodule.mem_sup_left hv)
    · apply Submodule.smul_mem
      exact Submodule.add_mem _ (Submodule.mem_sup_left (degree_step hu y))
        (Submodule.mem_sup_right (degree_step hv y))

theorem row_layers [Fintype X] [Fintype Y] [Nonempty Y] (f : X → Y → Bool) :
    Fintype.card (Set.range f) ≤ finrank ℝ (degree f (Fintype.card Y)) +
      finrank ℝ (degree f (Fintype.card Y + 1)) := by
  let M : Matrix X (Set.range f) ℝ := Matrix.of fun i a => test f a.val univ i
  choose c hc using fun a : Set.range f => a.property
  have he : M.submatrix c id = 1 := by
    ext i j
    rw [Matrix.one_apply]
    change (∏ y, if f (c i) y = j.val y then (1 : ℝ) else 0) = _
    rw [hc]
    by_cases h : i = j
    · subst j
      simp
    rw [ite_eq_right h]
    obtain ⟨y, hy⟩ := Function.ne_iff.mp (show i.val ≠ j.val from fun a => h (Subtype.ext a))
    exact prod_eq_zero (mem_univ y) (ite_eq_right hy)
  have hr := M.rank_submatrix_le c id
  rw [he, Matrix.rank_one] at hr
  let U := degree f (Fintype.card Y)
  let V := degree f (Fintype.card Y + 1)
  have hs : Submodule.span ℝ (Set.range M.col) ≤ U ⊔ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    have hm := test_mem f a.val univ
    rw [card_univ] at hm
    exact hm
  rw [← Matrix.finrank_span_range_col] at hr
  exact hr.trans ((Submodule.finrank_mono hs).trans ((Nat.le_add_right _ _).trans
    (Submodule.finrank_sup_add_finrank_inf_eq U V).le))

end LogRank.Rigid
