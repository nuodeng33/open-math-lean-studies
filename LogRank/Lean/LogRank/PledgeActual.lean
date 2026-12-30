module

public import LogRank.PledgeMatching
public import LogRank.PledgeLoss

/-! Only actual columns outside one error set must have certificates.
A label need only work on its own certified set of columns. -/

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

def Local (f : X → Y → Bool) (l : Fin r ↪ X) (C : I → Y → Bool)
    (g : Y → Bool) (E : Finset Y) (k : ℕ) :=
  ∀ y ∉ E, ∃ i, ∃ S : Finset (Fin r), S.card ≤ k ∧
    ∀ z ∉ E, (∀ j ∈ S, f (l j) z = f (l j) y) → g z = C i z

def Covered (f : X → Y → Bool) (l : Fin r ↪ X) (C : I → Y → Bool)
    (k n : ℕ) (g : Y → Bool) :=
  ∃ E : Finset Y, n*E.card ≤ Fintype.card Y ∧ Local f l C g E k

theorem avoid [Nonempty Y] (hr : 64 ≤ r) (he : r^3*E.card ≤ Fintype.card Y) :
    ∃ y, y ∉ E := by
  have hh := (Nat.mul_le_mul_right E.card ((show 2 ≤ r by omega).trans
    (show r ≤ r^3 by simpa using Nat.pow_le_pow_right (by omega : 0 < r) (by decide : 1 ≤ 3)))).trans he
  have := Fintype.card_pos (α:=Y)
  obtain ⟨y,_,hy⟩ := exists_mem_notMem_of_card_lt_card
    (show E.card < (univ : Finset Y).card by rw [card_univ];omega)
  exact ⟨y,hy⟩

theorem witness [Nonempty Y] (hr : 64 ≤ r) (he : r^3*E.card ≤ Fintype.card Y)
    (hp : Local f l C g E k) (hb : r^3*(bad D C).card ≤ Fintype.card Y) :
    D.Nonempty := by
  obtain ⟨y,hy⟩ := avoid hr he
  obtain ⟨j,_⟩ := hp y hy
  obtain ⟨x,hx⟩ := avoid hr hb
  have hu : GoodAt D C x := Classical.byContradiction fun hn => hx (mem_filter.mpr ⟨mem_univ _,hn⟩)
  obtain ⟨A,hA,_⟩ := hu j j
  exact ⟨A,hA⟩

theorem actual [Nonempty Y] (hl : Locked f D l (4*k) n) (ht : 4*k+1 ≤ r)
    (hr : 64 ≤ r) (hp : Local f l C g E k)
    (hb : r^3*(bad D C).card ≤ Fintype.card Y) (hs : r^3 ≤ n)
    (he : n*E.card ≤ Fintype.card Y) (hg : affine f g) :
    (∃ i, ∀ y ∉ E, GoodAt D C y → g y = C i y) ∨
      ∃ i, (∀ y ∉ E, GoodAt D C y → g y = f (l i) y) ∨
        ∀ y ∉ E, GoodAt D C y → g y = !(f (l i) y) := by
  let J := {y : Y // y ∉ E}
  have hE := (Nat.mul_le_mul_right _ hs).trans he
  have hD := witness hr hE hp hb
  choose c S hS hw using fun j : J => hp j.val j.property
  let T : Chart J r k := {
    pts := fun j => reply f l j.val
    use := S
    short := hS
    full := fun A hA b => by
      obtain ⟨y,hy,h⟩ := hits hl ht hD he A hA b
      exact ⟨⟨y,hy⟩,h⟩ }
  have hm : TrueOn f l T (C ∘ c) E g := fun j y hy h => hw j y hy h
  have eq (y) (hy : y ∉ E) : g y = C (c ⟨y,hy⟩) y := hw _ y hy fun _ _ => rfl
  have ha (y) (hy : GoodAt D C y) : GoodAt D (C ∘ c) y := fun i j => hy (c i) (c j)
  rcases classification (by omega) (matched hl ht hg hm he) with h|⟨i,h|h⟩
  · obtain ⟨z,hz⟩ := avoid hr hE
    exact .inl ⟨c ⟨z,hz⟩,fun y hy hy' => (eq y hy).trans (h ⟨y,hy⟩ ⟨z,hz⟩ y (ha y hy'))⟩
  · exact .inr ⟨i,.inl fun y hy hy' => (eq y hy).trans (h ⟨y,hy⟩ y (ha y hy'))⟩
  exact .inr ⟨i,.inr fun y hy hy' => (eq y hy).trans (h ⟨y,hy⟩ y (ha y hy'))⟩

end LogRank.Pledge
