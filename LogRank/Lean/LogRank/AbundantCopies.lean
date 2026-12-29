module

public import LogRank.AbundantFrequency

/-! Distinct witnesses for every word and every copy on one fixed set of coordinates. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Abundant

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Erasure LogRank.Positive
variable {s j a z N l : ℕ} {f : X → Y → Bool} {E : Matrix X Y ℝ}

variable {D : Finset X} {V : Finset Y}

structure Copies (f : X → Y → Bool) (D : Finset X) (V : Finset Y) (k : ℕ) where
  rows : Fin D.card ↪ X
  labels : ((Fin D.card → Bool) × Fin k) ↪ Y
  support : ∀ i, rows i ∈ D
  inside : ∀ w, labels w ∈ V
  reads : ∀ i w, f (rows i) (labels w) = w.1 i

theorem Thick.copies [Fintype Y] (h : Thick f V N D)
    (hk : N*(k-1) < Fintype.card Y) : Nonempty (Copies f D V k) := by
  let v := (Fintype.equivFinOfCardEq (Fintype.card_coe D)).symm
  let p (i : Fin D.card) := (v i).val
  have hp : Function.Injective p := Subtype.val_injective.comp v.injective
  let B (w : Fin D.card → Bool) := (univ.filter fun i => w i = true).image p
  have hb (w : Fin D.card → Bool) : B w ⊆ D := by
    rintro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact (v j).property
  have hh (w : Fin D.card → Bool) : Nonempty (Fin k ↪ ↥(pool f V D (B w))) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin,Fintype.card_coe]
    by_contra! hn
    exact hk.not_ge ((h _ (hb w)).trans (Nat.mul_le_mul_left _ (by omega)))
  let y (w : Fin D.card → Bool) := (hh w).some
  let a (w : (Fin D.card → Bool) × Fin k) : Y := (y w.1 w.2).val
  have hv (w) : a w ∈ V ∧ tag f D (a w) = B w.1 := mem_filter.mp (y w.1 w.2).property
  have he (i : Fin D.card) (w) : f (p i) (a w) = w.1 i := by
    have hm : p i ∈ B w.1 ↔ w.1 i = true := by simp [B,hp.eq_iff]
    rw [← (hv w).2,tag_mem,and_iff_right (show p i ∈ D from (v i).property)] at hm
    exact Bool.eq_iff_iff.mpr hm
  have ha : Function.Injective a := by
    rintro ⟨w,i⟩ ⟨u,j⟩ hw
    have hu : w = u := by
      funext x
      exact (he x (w,i)).symm.trans ((congrArg (f (p x)) hw).trans (he x (u,j)))
    subst u
    have : i = j := (y w).injective (Subtype.ext hw)
    rw [this]
  exact ⟨⟨⟨p,hp⟩,⟨a,ha⟩,fun i => (v i).property,fun w => (hv w).1,he⟩⟩

def Copies.one (C : Copies f D V 1) (he : ∀ i ∈ D, ∀ y ∈ V, E i y = 0) :
    Cube f E D.card where
  points := C.rows
  labels := ⟨fun w => C.labels (w,0),fun _ _ h => congrArg Prod.fst (C.labels.injective h)⟩
  clear := fun i w => he _ (C.support i) _ (C.inside (w,0))
  reads := fun i w => C.reads i (w,0)

end LogRank.Abundant
