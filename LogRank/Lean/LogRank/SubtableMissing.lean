module

public import LogRank.SubtableMajor

/-! There is a nonempty restriction resisting every inexpensive patch with both retained fractions at least fifteen sixteenths. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Subtable

open Finset Matrix LogRankConjecture Relay
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {f : X → Y → Bool}

theorem Major.frequent (h : ∀ (R : Finset X) (C : Finset Y), R.Nonempty → C.Nonempty →
    Major (fun i : R => fun j : C => f i j) c) : Polar.Frequent f (15/16) (15/16) c := by
  intro R C
  by_cases hr : R.Nonempty
  · by_cases hc : C.Nonempty
    · let : Nonempty ↥R := hr.to_subtype
      let : Nonempty ↥C := hc.to_subtype
      obtain ⟨U,V,hu,hv,P,hd,he⟩ := h R C hr hc
      have hm : Computes (fun i : U => fun j : V => f i.val j.val) c := by
        obtain ⟨Q,hq,hq'⟩ := pull_protocol P (Subtype.val : U → R) (Subtype.val : V → C)
        exact ⟨Q,funext fun i => funext fun j =>
          (hq' i j).trans (he i i.property j j.property),hq.trans_le hd⟩
      refine ⟨_,_,?_,?_,?_,?_,Relay.on_image (f := f) (Relay.positive hu) (Relay.positive hv)
        Subtype.val Subtype.val hm⟩
      · intro i hi
        obtain ⟨x,_,rfl⟩ := mem_image.mp hi
        exact x.property
      · intro i hi
        obtain ⟨x,_,rfl⟩ := mem_image.mp hi
        exact x.property
      · rw [card_image_of_injective _ Subtype.val_injective]
        rw [Fintype.card_coe] at hu
        linarith only [show (15:ℝ)*R.card ≤ 16*U.card by exact_mod_cast hu]
      · rw [card_image_of_injective _ Subtype.val_injective]
        rw [Fintype.card_coe] at hv
        linarith only [show (15:ℝ)*C.card ≤ 16*V.card by exact_mod_cast hv]
    rw [not_nonempty_iff_eq_empty.mp hc]
    exact ⟨R,∅,Subset.rfl,Subset.rfl,by nlinarith [show (0:ℝ) ≤ R.card by positivity],
      by simp,Polar.empty f R c⟩
  rw [not_nonempty_iff_eq_empty.mp hr]
  exact ⟨∅,C,Subset.rfl,Subset.rfl,by simp,by nlinarith [show (0:ℝ) ≤ C.card by positivity],
    Polar.transpose (Polar.empty (Function.swap f) C c)⟩

variable [Fintype X] [Fintype Y]

theorem missing (hh : c+2*min c (Nat.log 2 (commMatrix f).rank) < detCommComplexity f) :
    ∃ (U : Finset X) (V : Finset Y), U.Nonempty ∧ V.Nonempty ∧
      ¬ Major (fun i : U => fun j : V => f i j) c := by
  by_contra! hn
  exact hh.not_ge (Polar.fifteen (Major.frequent hn))

end LogRank.Subtable
