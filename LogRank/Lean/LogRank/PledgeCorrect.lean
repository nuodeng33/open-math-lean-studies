module

public import LogRank.PledgeActual

/-! A candidate label and one correction suffice even if the
certificates on actual columns were supplied with no selection rule. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Pledge

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture Echo Braid Latch Glide Literals Oracle
variable {X Y I J : Type} {f : X → Y → Bool} {a d h k m n r s t u R : ℕ}
variable {l : Fin r ↪ X} {C : I → Y → Bool} {g : Y → Bool} {D : Finset (Finset Y)}
variable {i : Fin r} {j z : J}

variable [Fintype Y] {E : Finset Y}

theorem approximate [Nonempty Y] (hr : 64 ≤ r) (he : r^3*E.card ≤ Fintype.card Y)
    (hb : r^3*(bad D C).card ≤ Fintype.card Y)
    {z : Y → Bool} (hh : ∀ y ∉ E, GoodAt D C y → g y = z y) :
    Glide.Close r g z := by
  have hu : diff g z ⊆ E ∪ bad D C := by
    intro y hy
    by_cases h : y ∈ E
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,fun h' =>
      (mem_filter.mp hy).2 (hh y h h')⟩)
  have ht := Nat.mul_le_mul_left (r^3) ((card_le_card hu).trans (card_union_le ..))
  rw [mul_add] at ht
  have ht' : r^3*(diff g z).card ≤ 2*Fintype.card Y := by omega
  have hq : Glide.thin r ≤ r^3 := by
    unfold Glide.thin
    nlinarith only [hr,Nat.mul_le_mul_right (r^2) hr,
      Nat.pow_le_pow_left (show r+1 ≤ 2*r by omega) 2]
  exact ((Nat.mul_le_mul_right _ hq).trans ht').trans_lt
    (Nat.mul_lt_mul_of_pos_right (by decide) Fintype.card_pos)

theorem restrict [Fintype X] (hc : Stable f 1 a) (ha : 0 < a)
    (hr : 64 ≤ (bitMatrix f).rank)
    (hl : Locked f D l (4*k) n) (ht : 4*k+1 ≤ r) (hr' : r = (bitMatrix f).rank)
    (hb : r^3*(bad D C).card ≤ Fintype.card Y) (hs : r^3 ≤ n)
    (hg : affine f g) (hh : Covered f l C k n g) :
    g ∈ candidates f C ∨ ReadsOne f l g := by
  subst r
  let _ := hc.right
  obtain ⟨E,he,hp⟩ := hh
  have hE := (Nat.mul_le_mul_right _ hs).trans he
  rcases actual hl ht hr hp hb hs he hg with ⟨i,h⟩|⟨i,h|h⟩
  · exact .inl (mem_candidates.mpr ⟨hg,i,approximate hr hE hb h⟩)
  · exact .inr ⟨i,.inl (Glide.correct hc ha hr hg (Glide.row f (l i))
      (approximate hr hE hb h))⟩
  exact .inr ⟨i,.inr (Glide.correct hc ha hr hg (Glide.complement f (l i))
    (approximate hr hE hb h))⟩

theorem total (hs : Solves f l C m k g) : Covered f l C k (Oracle.price r m k) g := by
  obtain ⟨P,hp,h⟩ := hs
  refine ⟨_,h,fun y _ => ?_⟩
  obtain ⟨S,hS,h₁⟩ := hp (reply f l y)
  refine ⟨P (reply f l y),S,hS,fun z hz he => ?_⟩
  have hh : g z = answer f l P C z :=
    Classical.byContradiction fun hn => hz (mem_filter.mpr ⟨mem_univ _,hn⟩)
  rw [hh,answer,h₁ (reply f l z) he]

end LogRank.Pledge
