module

public import LogRank.PolarFull

/-! The hereditary criterion uses only subsets of the original inputs. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Polar

open Finset Matrix LogRankConjecture Relay
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {f : X → Y → Bool} {R S R' : Finset X} {C T C' : Finset Y}

theorem of_typical (h : Typical f c) : Frequent f (15/16) (15/16) c := by
  intro R C
  by_cases hr : R.Nonempty
  · by_cases hc : C.Nonempty
    · let : Nonempty ↥R := hr.to_subtype
      let : Nonempty ↥C := hc.to_subtype
      obtain ⟨U,V,hu,hv,hp⟩ := h R C Subtype.val Subtype.val
      refine ⟨_,_,?_,?_,?_,?_,on_image (positive hu) (positive hv) _ _ hp⟩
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
      by simp,empty f R c⟩
  rw [not_nonempty_iff_eq_empty.mp hr]
  exact ⟨∅,C,Subset.rfl,Subset.rfl,by simp,by nlinarith [show (0:ℝ) ≤ C.card by positivity],
    transpose (empty (Function.swap f) C c)⟩

end LogRank.Polar
