module

public import LogRank.OracleCube
public import LogRank.GlideLarge

/-! Once the finite differences are fixed, all the adaptive routing
can be removed except for reading one bit or correcting a fixed label. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Oracle

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture Echo Braid Latch Glide Literals
variable {X Y I J : Type} {f : X → Y → Bool} {a b d h k m n r s t u R : ℕ}
variable {l : Fin r ↪ X} {P : (Fin r → Bool) → I} {C : I → Y → Bool}
variable {g : Y → Bool} {D : Finset (Finset Y)}

variable [Fintype Y]

def omitted (D : Finset (Finset Y)) (P : (Fin r → Bool) → I) (C : I → Y → Bool) :=
  univ.filter fun y => ¬Good D P C y

theorem close [Nonempty Y] (hr : 64 ≤ r)
    (hb : r^3*(omitted D P C).card ≤ Fintype.card Y) (hs : r^3 ≤ n)
    (he : n*(diff g (answer f l P C)).card ≤ Fintype.card Y)
    {z : Y → Bool} (hz : ∀ y, Good D P C y → answer f l P C y = z y) :
    Glide.Close r g z := by
  have hu : diff g z ⊆ omitted D P C ∪ diff g (answer f l P C) := by
    intro y hy
    by_cases h : Good D P C y
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,fun he' =>
        (mem_filter.mp hy).2 (he'.trans (hz _ h))⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
  have ht := Nat.mul_le_mul_left (r^3) ((card_le_card hu).trans (card_union_le ..))
  rw [mul_add] at ht
  have hw := (Nat.mul_le_mul_right _ hs).trans he
  have ht' : r^3*(diff g z).card ≤ 2*Fintype.card Y := by omega
  have hq : Glide.thin r ≤ r^3 := by
    unfold Glide.thin
    nlinarith only [hr,Nat.mul_le_mul_right (r^2) hr,
      Nat.pow_le_pow_left (show r+1 ≤ 2*r by omega) 2]
  exact ((Nat.mul_le_mul_right _ hq).trans ht').trans_lt
    (Nat.mul_lt_mul_of_pos_right (by decide) Fintype.card_pos)

variable [Fintype X]

theorem collapse (hc : Stable f 1 a) (ha : 0 < a) (hr : 64 ≤ (bitMatrix f).rank)
    (hl : Locked f D l (4*k) n) (ht : 4*k+1 ≤ r)
    (hp : Short P k) (hg : affine f g)
    (hb : (bitMatrix f).rank^3*(omitted D P C).card ≤ Fintype.card Y)
    (hs : (bitMatrix f).rank^3 ≤ n)
    (he : n*(diff g (answer f l P C)).card ≤ Fintype.card Y)
    (hr' : r = (bitMatrix f).rank) :
    Glide.Close (bitMatrix f).rank g (C (P (base r))) ∨ ReadsOne f l g := by
  subst r
  let _ := hc.right
  have hu := classify (P:=P) (C:=C) (D:=D) (fun i b c _ _ hy hz =>
    fixed hl ht hp hg he i b c hy hz)
  rcases hu with h | ⟨i,h|h⟩
  · exact .inl (close hr hb hs he (fun y hy => h y hy _))
  · exact .inr ⟨i,.inl (correct hc ha hr hg (Glide.row f (l i))
      (close hr hb hs he (fun y hy => h y hy (reply f l y))))⟩
  exact .inr ⟨i,.inr (correct hc ha hr hg (Glide.complement f (l i))
    (close hr hb hs he (fun y hy => h y hy (reply f l y))))⟩

end LogRank.Oracle
