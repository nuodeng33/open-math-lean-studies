module

public import LogRank.MotionWalk
public import Mathlib.GroupTheory.Coset.Card

/-! A single index for the occupied cosets suffices before a private correction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Motion

open Finset Matrix Compression Moment Periods
open scoped Classical
variable {X Y Z Q : Type} {n k p q t h L d b c u m e r : ℕ}

variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I] {χ : I → G → ℝ}
  {K H : AddSubgroup G} {B S U : Finset G}

variable {g : X → Y → Bool} {ρ : G → Y → Y}

open LogRankConjecture

def drift (ρ : G → Y → Y) (H : AddSubgroup G) (a : H) := ρ a.val

omit [Fintype G] in
theorem Acts.drift (ha : Acts ρ) (H : AddSubgroup G) : Acts (Motion.drift ρ H) :=
  ⟨ha.zero,fun t s => ha.add t.val s.val⟩

def useShift (g : X → Y → Bool) (ρ : G → Y → Y) (S : Finset G) (x : X) (p : Y × S) :=
  moveBit g ρ x (p.1,p.2.val)

omit [Fintype G] in
theorem coset_cost (ha : Acts ρ) (hh : Computes (moveBit g (drift ρ H)) d)
    {t : G} (hc : Cheap g ρ c t) {s : Z → G} (hs : ∀ z, s z - t ∈ H)
    (y : Z → Y) :
    Computes (fun x z => moveBit g ρ x (y z,s z)) (c+d) := by
  let a (z) : H := ⟨s z-t,hs z⟩
  have ht (z) : ρ (s z) (y z) = drift ρ H (a z) (ρ t (y z)) := by
    simp only [drift,a,← ha.add,sub_add_cancel]
  have he := chain (g := g) (a := y) (b := ρ t ∘ y)
    (d := fun z => drift ρ H (a z) (ρ t (y z)))
    (m := c) (n := d) (Computes.pullInputs hc id y)
    (hh.pullInputs id (fun z => (ρ t (y z),a z)))
  simp only [moveBit,ht]
  exact he

theorem small_quotient (hd : Fintype.card G ≤ 2^e * (points H).card) :
    Nat.card (G ⧸ H) ≤ 2^e := by
  rw [← subgroup_count,← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,
    AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H] at hd
  exact Nat.le_of_mul_le_mul_right hd Nat.card_pos

theorem request (ha : Acts ρ) (hd : Fintype.card G ≤ 2^e * (points H).card)
    (hh : Computes (moveBit g (drift ρ H)) d)
    (hc : ∀ t ∈ S, Cheap g ρ c t) (hs : S.Nonempty) :
    Computes (useShift g ρ S) (e+(c+d)) := by
  let z : S → G ⧸ H := fun t => t.val
  let T := Set.range z
  let q := Set.rangeFactorization z
  have : Nonempty T := ⟨q ⟨hs.choose,hs.choose_spec⟩⟩
  have ht : Fintype.card T ≤ 2^e := by
    apply (Fintype.card_le_of_injective (Subtype.val : T → G ⧸ H)
      Subtype.val_injective).trans
    rw [← Nat.card_eq_fintype_card]
    exact small_quotient hd
  let s := fun i : T => i.property.choose
  let a (t : S) : H :=
    ⟨t.val - (s (q t)).val,QuotientAddGroup.eq_iff_sub_mem.mp (q t).property.choose_spec.symm⟩
  let b (i : T) (t : S) := (a t).val + (s i).val
  have hb (i : T) (t : S) : b i t - (s i).val ∈ H := by
    simp only [b,add_sub_cancel_right]
    exact (a t).property
  have he (i : T) :=
    coset_cost ha hh (hc _ (s i).property) (s := fun p : Y × S => b i p.2)
      (fun p => hb i p.2) Prod.fst
  unfold Computes at he
  choose P hp hd' using he
  obtain ⟨P',hx,hy⟩ := sendRight ht (fun p : Y × S => q p.2) P hd'
  refine ⟨P',?_,hx⟩
  funext x p
  rw [hy,hp]
  simp only [b,a,sub_add_cancel,useShift]

end LogRank.Motion
