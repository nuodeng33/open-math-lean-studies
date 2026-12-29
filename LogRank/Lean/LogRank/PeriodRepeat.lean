module

public import LogRank.PeriodCenter

/-! Words without singleton letters factor through an alphabet of at most half the length. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Periods

open Finset Matrix Compression Moment
open scoped Classical
variable {A B I J G X Y : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype J]
  [Fintype G] [Fintype X] [Fintype Y] {p q k t n : ℕ}


omit [Fintype A] in
theorem paired_letters (w : Fin (2*q) → A) (h : ¬lonely w) :
    (univ.image w).card ≤ q := by
  let S := univ.image w
  have hm : Set.MapsTo w (↑(univ : Finset (Fin (2*q)))) (↑S) :=
    fun i _ => mem_image_of_mem _ (mem_univ i)
  have he (a : A) (ha : a ∈ S) : 2 ≤ (univ.filter fun i => w i=a).card := by
    obtain ⟨i,_,hi⟩ := mem_image.mp ha
    have hs : i ∈ univ.filter (fun j => w j=a) := mem_filter.mpr ⟨mem_univ _,hi⟩
    have hl := card_pos.mpr ⟨_,hs⟩
    by_contra! hn
    obtain ⟨j,hj⟩ := card_eq_one.mp (show (univ.filter fun r => w r = a).card = 1 by omega)
    apply h
    refine ⟨a,i,hi,?_⟩
    intro r hr
    have hx : r ∈ univ.filter (fun j => w j=a) := mem_filter.mpr ⟨mem_univ _,hr⟩
    rw [hj,mem_singleton] at hs hx
    exact hx.trans hs.symm
  have he' := sum_le_sum he
  rw [← card_eq_sum_card_fiberwise hm,card_univ,Fintype.card_fin,sum_const,
    smul_eq_mul] at he'
  change S.card ≤ q
  omega

omit [Fintype A] in
theorem pair_code [Nonempty A] (w : Fin (2*q) → A) (h : ¬lonely w) :
    ∃ (a : Fin q → A) (j : Fin (2*q) → Fin q), w = a ∘ j := by
  let S := univ.image w
  let e := S.equivFin.toEmbedding.trans (Fin.castLEEmb (paired_letters w h))
  let a := Function.extend e (fun x : S => x.val) (fun _ => Classical.arbitrary A)
  let j (i : Fin (2*q)) := e ⟨w i,mem_image_of_mem _ (mem_univ i)⟩
  exact ⟨a,j,funext fun i => (e.injective.extend_apply (fun x : S => x.val)
    (fun _ => Classical.arbitrary A) ⟨w i,mem_image_of_mem _ (mem_univ i)⟩).symm⟩

theorem repeated_count (A : Type) [Fintype A] [Nonempty A] (q : ℕ) :
    (univ.filter (fun w : Fin (2*q) → A => ¬lonely w)).card ≤
      (Fintype.card A)^q * q^(2*q) := by
  let F (z : (Fin q → A) × (Fin (2*q) → Fin q)) := z.1 ∘ z.2
  have hs : univ.filter (fun w : Fin (2*q) → A => ¬lonely w) ⊆ univ.image F := by
    intro w hw
    obtain ⟨a,j,h⟩ := pair_code w (mem_filter.mp hw).2
    exact mem_image.mpr ⟨(a,j),mem_univ _,h.symm⟩
  exact (card_le_card hs).trans (card_image_le.trans (by simp))

end LogRank.Periods
