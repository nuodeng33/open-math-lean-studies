module

public import LogRank.ErasureRich
public import Mathlib.Combinatorics.SetFamily.Shatter

/-! Many complete traces force a true binary cube with no erased cells. The witnessing columns can all be chosen distinct. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Erasure

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Greedy
variable {z a s j : ℕ} {f : X → Y → Bool}

variable {E : Matrix X Y ℝ}

structure Cube (f : X → Y → Bool) (E : Matrix X Y ℝ) (n : ℕ) where
  points : Fin n ↪ X
  labels : (Fin n → Bool) ↪ Y
  clear : ∀ i w, E (points i) (labels w) = 0
  reads : ∀ i w, f (points i) (labels w) = w i

def Small (f : X → Y → Bool) (E : Matrix X Y ℝ) (d : ℕ) :=
  ∀ {n : ℕ}, Cube f E n → n ≤ d

variable [Fintype Y]

theorem shatter {l : Fin m ↪ X} {D : Finset (Fin m)}
    (hs : (patterns f E l).Shatters D) : Nonempty (Cube f E D.card) := by
  let v := (Fintype.equivFinOfCardEq (Fintype.card_coe D)).symm
  let p (i : Fin D.card) := (v i).val
  have hp : Function.Injective p := Subtype.val_injective.comp v.injective
  have hh (w : Fin D.card → Bool) : ∃ y, clear E l y ∧ ∀ i, f (l (p i)) y = w i := by
    let B := (univ.filter fun i => w i = true).image p
    have hb : B ⊆ D := by
      rintro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact (v j).property
    obtain ⟨P,hP,he⟩ := hs hb
    obtain ⟨y,hy,rfl⟩ := mem_patterns.mp hP
    refine ⟨y,hy,fun i => ?_⟩
    have hm : p i ∈ B ↔ w i = true := by simp [B,hp.eq_iff]
    rw [← he,mem_inter] at hm
    exact Bool.eq_iff_iff.mpr (by rw [← mem_word,← hm,and_iff_right (v i).property])
  choose y hy hval using hh
  have hi : Function.Injective y := by
    intro u w hu
    funext i
    rw [← hval u i,← hval w i,hu]
  exact ⟨⟨(⟨p,hp⟩ : Fin D.card ↪ Fin m).trans l,⟨y,hi⟩,
    fun i w => hy w (p i),fun i w => hval w i⟩⟩

theorem Small.count (h : Small f E d) (l : Fin m ↪ X) :
    (patterns f E l).card ≤ (m+1)^d := by
  apply (card_le_card_shatterer _).trans
  apply le_trans _ (Profile.small_size m d)
  apply card_le_card
  intro D hD
  exact mem_filter.mpr ⟨mem_univ _,h (shatter (mem_shatterer.mp hD)).some⟩

theorem Small.few (h : Small f E d) (s : ℕ) : Few f E s (height s*d) := by
  intro m hm l
  apply (h.count l).trans
  rw [pow_mul]
  exact Nat.pow_le_pow_left ((Nat.succ_le_succ hm).trans (lt_two_height s)) _

end LogRank.Erasure
