module

public import LogRank.ReadoutModel

/-! Each finite menu selected from the full family is also a finite catalogue in the monograph. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Readout

open Finset Real
open scoped Classical
open Matrix LogRankConjecture StructureCompetition
variable {X Y I J K : Type} {r k d n m j : ℕ} {f : X → Y → Bool}
variable {a b p q t : ℝ}

section General
variable {D : Type} [PseudoMetricSpace D] {A : Set D} {S : I → Set D}

theorem restrict_catalogue (hk : IsCompact A) (he : A.Nonempty)
    (T : Finset I) (hT : T.Nonempty) (hj : T.card ≤ j) :
    W (fun i : T => S i.val) A j ≤ menuErr S A T hT := by
  let _ : Nonempty (↥T) := hT.to_subtype
  refine (W_le_menuErr _ hk he univ univ_nonempty (by simpa using hj)).trans ?_
  apply (menuErr_le_iff _ he _ _ _ hk).mpr
  intro x hx
  obtain ⟨i,hi,hmin⟩ := Finset.exists_mem_eq_inf' hT (fun i => strategyErr S i x)
  have hl : menuPointErr S T hT x = strategyErr S i x := hmin
  have hc := menuPointErr_le_menuErr S hk T hT hx
  rw [hl] at hc
  exact (Finset.inf'_le (f := fun a : T => strategyErr (fun u : T => S u.val) a x)
    (mem_univ (⟨i,hi⟩ : T))).trans hc

theorem finite_cover [Nonempty I] (hk : IsCompact A) (he : A.Nonempty)
    (hj : 1 ≤ j) (h : W S A j < t) :
    ∃ T : Finset I, T.Nonempty ∧ T.card ≤ j ∧
      ∀ x ∈ A, ∃ i ∈ T, strategyErr S i x < t := by
  obtain ⟨e,⟨T,hT,hc,rfl⟩,ht⟩ := exists_lt_of_csInf_lt (W_set_nonempty S A hj) h
  let _ : Nonempty (↥T) := hT.to_subtype
  have hw := restrict_catalogue (S := S) hk he T hT hc
  obtain ⟨_,_,_,hc'⟩ := (W_le_iff_closed_nbhd_cover _ hk he hj _).mp hw
  refine ⟨T,hT,hc,?_⟩
  intro x hx
  obtain ⟨i,_,h₁⟩ := Set.mem_iUnion₂.mp (hc' hx)
  exact ⟨i.val, i.property,lt_of_le_of_lt h₁ ht⟩

end General

theorem heavy {p : X → I → Prop} [Nonempty X] [Fintype X] {T : Finset I}
    (ht : T.Nonempty) (h : ∀ x : X, ∃ i ∈ T, p x i)
    (hj : T.card ≤ j) :
    ∃ i : I, ∃ U : Finset X, U.Nonempty ∧ Fintype.card X ≤ j * U.card ∧ ∀ x ∈ U, p x i := by
  choose g hg hg' using h
  let size (i : I) := (univ.filter fun x => g x = i).card
  obtain ⟨i,_,hmax⟩ := exists_max_image T size ht
  have hc : Fintype.card X ≤ j * size i := by
    calc
      _ = ∑ y ∈ T, size y := by
        rw [← card_univ]
        exact card_eq_sum_card_fiberwise (f := g) (fun x _ => hg x)
      _ ≤ ∑ _ ∈ T, size i := sum_le_sum (fun y hy => hmax y hy)
      _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ hj
  refine ⟨i,univ.filter (fun x => g x = i),Finset.card_pos.mp (Nat.pos_of_mul_pos_left
    (Fintype.card_pos.trans_le hc)),hc,?_⟩
  intro x hx
  have hi' := (mem_filter.mp hx).2
  exact hi' ▸ hg' x

end LogRank.Readout
