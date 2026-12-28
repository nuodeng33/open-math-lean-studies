module

public import LogRank.MatchEqual

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix

/-! The four intersections of two bipartitions of equal size. -/

private theorem select_legs {A B I : Type}
    (a : A → I) (b : B → I) (k : I → I ⊕ I)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hl : ∀ u, ∃ i, k i = Sum.inl (a u))
    (hr : ∀ v, ∃ i, k i = Sum.inr (b v)) :
    ∃ j : A ⊕ B → I, Function.Injective j ∧
      (∀ u, k (j (.inl u)) = .inl (a u)) ∧
      (∀ v, k (j (.inr v)) = .inr (b v)) := by
  choose f hf using hl
  choose g hg using hr
  refine ⟨Sum.elim f g, ?_, hf, hg⟩
  apply Function.Injective.sumElim
  · intro u v eq
    have he := congrArg k eq
    rw [hf, hf] at he
    exact ha (Sum.inl_injective he)
  · intro u v eq
    have he := congrArg k eq
    rw [hg, hg] at he
    exact hb (Sum.inr_injective he)
  intro u v eq
  have he := congrArg k eq
  rw [hf, hg] at he
  contradiction

/-- After permuting both inputs and outputs inside their own blocks, the
operation exchanges one common group of letters between the two blocks. -/
theorem route {I : Type} [Fintype I] (σ : Perm (I ⊕ I)) :
    ∃ (K L : Type) (_ : Fintype K) (_ : Fintype L) (e f p q : K ⊕ L ≃ I),
      (∀ k, σ (.inl (p (.inl k))) = .inl (e (.inl k))) ∧
      (∀ l, σ (.inl (p (.inr l))) = .inr (f (.inr l))) ∧
      (∀ k, σ (.inr (q (.inl k))) = .inr (f (.inl k))) ∧
      (∀ l, σ (.inr (q (.inr l))) = .inl (e (.inr l))) := by
  classical
  let P : I → Prop := fun k => ∃ i, σ (.inl i) = .inl k
  let R : I → Prop := fun k => ∃ i, σ (.inr i) = .inr k
  let K := Subtype P
  let L := {i // ¬P i}
  let A := Subtype R
  let B := {i // ¬R i}
  have hB (b : B) : ∃ i, σ (.inl i) = .inr b.val := by
    obtain ⟨i,hi⟩ := σ.surjective (.inr b.val)
    cases i with
    | inl i => exact ⟨i,hi⟩
    | inr i => exact (b.property ⟨i,hi⟩).elim
  have hL (b : L) : ∃ i, σ (.inr i) = .inl b.val := by
    obtain ⟨i,hi⟩ := σ.surjective (.inl b.val)
    cases i with
    | inl i => exact (b.property ⟨i,hi⟩).elim
    | inr i => exact ⟨i,hi⟩
  obtain ⟨p,hp,hpl,hpr⟩ := select_legs (fun k : K => k.val) (fun b : B => b.val)
    (fun i => σ (.inl i)) Subtype.val_injective Subtype.val_injective (fun k => k.property) hB
  obtain ⟨q,hq,hql,hqr⟩ := select_legs (fun a : A => a.val) (fun l : L => l.val)
    (fun i => (σ (.inr i)).swap) Subtype.val_injective Subtype.val_injective
    (fun a => by obtain ⟨i,hi⟩ := a.property; exact ⟨i, by rw [hi]; rfl⟩)
    (fun l => by obtain ⟨i,hi⟩ := hL l; exact ⟨i, by rw [hi]; rfl⟩)
  have hql' (k : A) : σ (.inr (q (.inl k))) = .inr k.val := by
    simpa using congrArg Sum.swap (hql k)
  have hqr' (l : L) : σ (.inr (q (.inr l))) = .inl l.val := by
    simpa using congrArg Sum.swap (hqr l)
  let e : K ⊕ L ≃ I := Equiv.sumCompl P
  let f : A ⊕ B ≃ I := Equiv.sumCompl R
  have he := Fintype.card_congr e
  have hf := Fintype.card_congr f
  have hi := Fintype.card_le_of_injective p hp
  have hj := Fintype.card_le_of_injective q hq
  rw [Fintype.card_sum] at he hf hi hj
  let a : K ≃ A := Fintype.equivOfCardEq (by omega)
  let b : L ≃ B := Fintype.equivOfCardEq (by omega)
  let p' := Equiv.ofBijective p ((Fintype.bijective_iff_injective_and_card p).mpr
    ⟨hp, by rw [Fintype.card_sum]; omega⟩)
  let q' := Equiv.ofBijective q ((Fintype.bijective_iff_injective_and_card q).mpr
    ⟨hq, by rw [Fintype.card_sum]; omega⟩)
  exact ⟨K,L,inferInstance,inferInstance,e,(a.sumCongr b).trans f,
    ((Equiv.refl K).sumCongr b).trans p', (a.sumCongr (Equiv.refl L)).trans q',
    hpl, fun l => hpr (b l), fun k => hql' (a k), hqr'⟩

end LogRank.Square
