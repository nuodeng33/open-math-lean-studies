module

public import LogRank.CondenseRules

/-! Extend both children on the same new rectangle before joining by the original speaker. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Condense

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {f : X → Y → Bool} {w : Word X Y m} {K : Box X Y}
  {S T : Finset (Fin m)} {p : Rule X Y m}

theorem row_split (hp : p ∈ choices f m d) (g : Fin m → Bool)
    (h : ∀ b : Bool, Works f w (p w K) (S.filter fun i => g i=b) T c (2^(c+1))) :
    Works f w K S T (c+1) d := by
  obtain ⟨q,hq,⟨h₁,h₂⟩,H⟩ := h false
  obtain ⟨q',hq',⟨h₃,h₄⟩,H'⟩ := h true
  refine ⟨_,joined true hp hq hq',⟨?_,?_⟩,?_⟩
  · intro i hi
    cases he : g i with
    | false => exact mem_union_left _ (h₁ i (mem_filter.mpr ⟨hi,he⟩))
    | true => exact mem_union_right _ (h₃ i (mem_filter.mpr ⟨hi,he⟩))
  · exact fun j hj => mem_inter.mpr ⟨h₂ j hj,h₄ j hj⟩
  exact Polar.transpose (Polar.glue (Polar.transpose H) (Polar.transpose H'))

theorem column_split (hp : p ∈ choices f m d) (g : Fin m → Bool)
    (h : ∀ b : Bool, Works f w (p w K) S (T.filter fun j => g j=b) c (2^(c+1))) :
    Works f w K S T (c+1) d := by
  obtain ⟨q,hq,⟨h₁,h₂⟩,H⟩ := h false
  obtain ⟨q',hq',⟨h₃,h₄⟩,H'⟩ := h true
  refine ⟨_,joined false hp hq hq',⟨?_,?_⟩,?_⟩
  · exact fun i hi => mem_inter.mpr ⟨h₁ i hi,h₃ i hi⟩
  · intro j hj
    cases he : g j with
    | false => exact mem_union_left _ (h₂ j (mem_filter.mpr ⟨hj,he⟩))
    | true => exact mem_union_right _ (h₄ j (mem_filter.mpr ⟨hj,he⟩))
  exact Polar.glue H H'

end LogRank.Condense
