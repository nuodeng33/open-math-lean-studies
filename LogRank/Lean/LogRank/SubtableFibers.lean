module

public import LogRank.SubtableTree

/-! Freeze the coordinates inspected by a fixed rule. Every remaining letter of a risky sample lies in the same small alphabet. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Subtable

open Finset Matrix LogRankConjecture Relay
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable [Fintype X] [Nonempty X]
    {p : Reader X m} {U : Finset (Fin m → X)} {S : Finset (Fin m)}

def risky (p : Reader X m) (s : Fin m → X) :=
  (∀ i, s i ∈ p s) ∧ 16*(p s).card < 15*Fintype.card X

omit [Nonempty X] in
theorem fixed (h : ∀ s ∈ U, risky p s)
    (hu : U.Nonempty) (hz : ∀ i ∈ S, ∀ x ∈ U, ∀ y ∈ U, x i = y i)
    (he : ∀ x y : Fin m → X, (∀ i ∈ S, x i = y i) → p x = p y) :
    16^(m-S.card)*U.card ≤ (15*Fintype.card X)^(m-S.card) := by
  obtain ⟨x,hx⟩ := hu
  have ha (s : U) (i : Fin m) : s.val i ∈ p x := by
    rw [he x s.val (fun j hj => hz j hj x hx s s.property)]
    exact (h _ s.property).1 i
  let T := univ \ S
  let g (s : U) (i : T) : p x := ⟨s.val i.val,ha s i⟩
  have hg : Function.Injective g := by
    intro s t hh
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ S
    · exact hz i hi s s.property t t.property
    exact congrArg Subtype.val (congrFun hh ⟨i,mem_sdiff.mpr ⟨mem_univ _,hi⟩⟩)
  have ht := Fintype.card_le_of_injective g hg
  rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe,
    show T.card = m-S.card by simp [T,card_sdiff_of_subset]] at ht
  apply (Nat.mul_le_mul_left _ ht).trans
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (h x hx).2.le _

theorem restrict_pos (S : Finset (Fin m)) (U : Finset (Fin m → X)) :
    ∃ V ⊆ U, U.card ≤ (Fintype.card X)^S.card*V.card ∧
      ∀ i ∈ S, ∀ x ∈ V, ∀ y ∈ V, x i = y i := by
  let g (s : U) (i : S) := s.val i.val
  obtain ⟨a,ha⟩ := Periods.largest g
  let V := U.filter (fun x => ∀ i, ∀ hi : i ∈ S, x i = a ⟨i,hi⟩)
  rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_coe] at ha
  refine ⟨V,filter_subset _ _,ha.trans (Nat.mul_le_mul_left _ ?_),?_⟩
  · apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
    exact fun s hs => mem_filter.mpr ⟨s.property,fun i hi =>
      congrFun (mem_filter.mp hs).2 ⟨i,hi⟩⟩
  intro i hi x hx y hy
  exact ((mem_filter.mp hx).2 i hi).trans ((mem_filter.mp hy).2 i hi).symm

end LogRank.Subtable
