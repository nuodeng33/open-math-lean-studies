module

public import LogRank.AbundantCopies

/-! After any colouring of the labels, a single colour still contains many disjoint complete copies. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Abundant

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Erasure LogRank.Positive
variable {s j a z N l : ℕ} {f : X → Y → Bool} {E : Matrix X Y ℝ}

variable [Fintype Y] [Nonempty Y]

omit [Fintype Y] in
theorem heavy [Fintype I] (a : Y → I) (V : Finset Y) :
    ∃ i : I, V.card ≤ Fintype.card I * (V.filter fun y => a y = i).card := by
  let _ : Nonempty I := Nonempty.map a ‹Nonempty Y›
  let u (i : I) := (V.filter fun y => a y = i).card
  obtain ⟨i,_,hi⟩ := exists_max_image univ u univ_nonempty
  refine ⟨i,?_⟩
  calc
    _ = ∑ j, u j := card_eq_sum_card_fiberwise (f := a) (fun _ _ => mem_univ _)
    _ ≤ ∑ _ : I, u i := sum_le_sum hi
    _ = _ := by rw [sum_const,card_univ,smul_eq_mul]

variable [Fintype X] [Nonempty X]

theorem Balanced.colour (h : Balanced f (2^(8*l)) t) (ht : 0 < t)
    (he : 128*t*nnz E ≤ Fintype.card X*Fintype.card Y)
    (hz : z+3 ≤ 5*l) (hd : (4+height t)*d ≤ l)
    [Fintype I] (hi : Fintype.card I ≤ 2^z) (a : Y → I) :
    ∃ (i : I) (D : Finset X) (W : Finset Y),
      D.card = d ∧ (∀ y ∈ W, a y = i) ∧ (∀ x ∈ D, ∀ y ∈ W, Erasure.mask E a i x y = 0) ∧
      Thick f W (2^(3*l+3+z)) D := by
  obtain ⟨U,V,_,hv,hc,hh⟩ := h.frequent ht he
  obtain ⟨i,hw⟩ := heavy a V
  let W := V.filter fun y => a y = i
  have hs : Fintype.card Y ≤ 2^(l+1+z)*W.card := by
    rw [pow_add,Nat.mul_assoc]
    exact hv.trans (Nat.mul_le_mul_left _ (hw.trans (Nat.mul_le_mul_right _ hi)))
  obtain ⟨D,hu,hD,hT⟩ := hh W (filter_subset _ _) _ d hs (by omega) hd
  rw [show l+1+z+2*l+2 = 3*l+3+z by omega] at hT
  refine ⟨i,D,W,hD,fun _ hy => (mem_filter.mp hy).2,fun x hx y hy => ?_,hT⟩
  obtain ⟨hy',hai⟩ := mem_filter.mp hy
  simp [Erasure.mask,hai,hc x (hu hx) y hy']

theorem Balanced.no_menu (h : Balanced f (2^(8*l)) t) (ht : 0 < t)
    (he : 128*t*nnz E ≤ Fintype.card X*Fintype.card Y)
    (hz : z+3 ≤ 5*l) (hd : (4+height t)*(d+1) ≤ l) :
    ¬ Menu f E d z := by
  rintro ⟨I,_,hi,a,ha⟩
  obtain ⟨i,D,W,hD,_,hc,hT⟩ := h.colour ht he hz hd hi a
  obtain ⟨C⟩ := hT.copies (k := 1) (by simpa using (Fintype.card_pos (α := Y)))
  have := ha i (C.one hc)
  omega

end LogRank.Abundant
