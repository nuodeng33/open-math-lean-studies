module

public import LogRank.Messages
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Dimension.Free

/-! Distinct Boolean rows can be labelled by their values on a
basis of actual columns. The same argument applies to the transpose. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank

open LogRankConjecture Module
open scoped Matrix

variable {X Y : Type}

theorem code_columns [Fintype Y] (M : Matrix X Y ℝ) :
    ∃ c : Fin M.rank ↪ Y, LinearIndependent ℝ (M.col ∘ c) ∧
      Submodule.span ℝ (Set.range (M.col ∘ c)) = Submodule.span ℝ (Set.range M.col) := by
  obtain ⟨κ,a,ha,he,hi⟩ := exists_linearIndependent' ℝ M.col
  let _ := Fintype.ofInjective a ha
  have hk : Fintype.card κ = M.rank := by
    rw [← finrank_span_eq_card hi,he,Matrix.finrank_span_range_col]
  let g := (Fintype.equivFinOfCardEq hk).symm
  refine ⟨⟨a ∘ g,ha.comp g.injective⟩,hi.comp g g.injective,?_⟩
  change Submodule.span ℝ (Set.range ((M.col ∘ a) ∘ g)) = _
  rw [g.surjective.range_comp,he]

/-- Testing arbitrary rows on the selected columns detects equality. -/
theorem matrix_row_separator [Fintype Y] (M : Matrix X Y ℝ) :
    ∃ c : Fin M.rank ↪ Y, ∀ x x', M x = M x' ↔ ∀ i, M x (c i) = M x' (c i) := by
  obtain ⟨c,_,he⟩ := code_columns M
  refine ⟨c,fun x x' => ⟨fun h i => congrFun h _,fun h => ?_⟩⟩
  let L : (X → ℝ) →ₗ[ℝ] ℝ := (LinearMap.proj x : (X → ℝ) →ₗ[ℝ] ℝ) - (LinearMap.proj x' : (X → ℝ) →ₗ[ℝ] ℝ)
  have hs : Submodule.span ℝ (Set.range M.col) ≤ L.ker := by
    rw [← he]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact sub_eq_zero.mpr (h i)
  funext y
  exact sub_eq_zero.mp (hs (Submodule.subset_span (Set.mem_range_self y)))

theorem row_separator [Fintype Y] (f : X → Y → Bool) :
    ∃ c : Fin (bitMatrix f).rank ↪ Y, ∀ x x', f x = f x' ↔ ∀ i, f x (c i) = f x' (c i) := by
  obtain ⟨c,hc⟩ := matrix_row_separator (bitMatrix f)
  refine ⟨c,fun x x' => ⟨fun h i => congrFun h _,fun h => ?_⟩⟩
  have he := (hc x x').mpr fun i => by rw [bitMatrix_apply,bitMatrix_apply,h]
  funext y
  have hy := congrFun he y
  cases hv : f x y <;> cases hv' : f x' y <;> simp [hv,hv'] at hy ⊢

theorem row_codes [Fintype Y] (f : X → Y → Bool) :
    ∃ code : X → Fin (bitMatrix f).rank → Bool,
      ∀ x x', code x = code x' ↔ f x = f x' := by
  obtain ⟨c,hc⟩ := row_separator f
  exact ⟨fun x i => f x (c i),fun x x' => funext_iff.trans (hc x x').symm⟩

variable [Fintype X] [Fintype Y]

theorem swap_rank (f : X → Y → Bool) :
    (bitMatrix (Function.swap f)).rank = (bitMatrix f).rank :=
  Matrix.rank_transpose (bitMatrix f)

theorem column_codes (f : X → Y → Bool) :
    ∃ code : Y → Fin (bitMatrix f).rank → Bool,
      ∀ y y', code y = code y' ↔ Function.swap f y = Function.swap f y' := by
  rw [← swap_rank f]
  exact row_codes (Function.swap f)

/-- Row count, including the empty-domain cases. -/
theorem row_card (f : X → Y → Bool) :
    Fintype.card (Set.range f) ≤ 2 ^ (bitMatrix f).rank := by
  obtain ⟨c,hc⟩ := row_separator f
  let g (x : Set.range f) (i : Fin (bitMatrix f).rank) := x.val (c i)
  have hg : Function.Injective g := by
    rintro ⟨_,⟨x,rfl⟩⟩ ⟨_,⟨y,rfl⟩⟩ h
    exact Subtype.ext ((hc x y).mpr fun i => congrFun h i)
  simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using
    Fintype.card_le_of_injective g hg

theorem column_card (f : X → Y → Bool) :
    Fintype.card (Set.range (Function.swap f)) ≤ 2 ^ (bitMatrix f).rank := by
  rw [← swap_rank f]
  exact row_card (Function.swap f)

/-- The first party sends one of the distinct rows, and the second
party sends one answer bit as required by the leaf-output model. -/
theorem computes_row_count (f : X → Y → Bool) {h : ℕ}
    (hc : Fintype.card (Set.range f) ≤ 2 ^ h) : Computes f (h+1) := by
  cases isEmpty_or_nonempty X with
  | inl he => exact ⟨.leaf false,funext fun x => isEmptyElim x,Nat.zero_le _⟩
  | inr he =>
    let _ : Nonempty (Set.range f) := (Set.range_nonempty f).to_subtype
    obtain ⟨P,hd,hp⟩ := sendLeft hc (Set.rangeFactorization f)
      (fun v => Protocol.sendRight v.val Protocol.leaf) (d := 1) (by intro; exact le_rfl)
    exact ⟨P,funext fun x => funext fun y => hp x y,hd⟩

theorem computes_rank_succ (f : X → Y → Bool) : Computes f ((bitMatrix f).rank + 1) :=
  computes_row_count f (row_card f)

theorem computes_column_count (f : X → Y → Bool) {h : ℕ}
    (hc : Fintype.card (Set.range (Function.swap f)) ≤ 2 ^ h) : Computes f (h+1) := by
  cases isEmpty_or_nonempty Y with
  | inl he => exact ⟨.leaf false,funext fun _ => funext fun y => isEmptyElim y,Nat.zero_le _⟩
  | inr he =>
    let _ : Nonempty (Set.range (Function.swap f)) :=
      (Set.range_nonempty (Function.swap f)).to_subtype
    obtain ⟨P,hd,hp⟩ := sendRight hc (Set.rangeFactorization (Function.swap f))
      (fun v => Protocol.sendLeft v.val Protocol.leaf) (d := 1) (by intro; exact le_rfl)
    exact ⟨P,funext fun x => funext fun y => hp x y,hd⟩

end LogRank
