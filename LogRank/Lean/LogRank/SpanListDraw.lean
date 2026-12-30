module

public import LogRank.BracketWide
public import LogRank.GreedyBasis

/-! An adaptive family in which a changed choice changes the
output at some changed position. Each prescribed ordered sublist has
at most as many preimages as assignments on the remaining positions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SpanList

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture Greedy Echo
variable {X Y Z I E : Type} {f : X → Y → Bool} {a b d h k m n r s t u : ℕ}


abbrev Input (n s : ℕ) := Fin n → Fin s

def Separates (L : Input n s → Fin n → X) :=
  ∀ p q, p ≠ q → ∃ i, p i ≠ q i ∧ L p i ≠ L q i

def miss (L : Input n s → Fin n → X) (e : Fin k ↪ Fin n) (B : Finset (Fin k → X)) :=
  univ.filter fun p => L p ∘ e ∈ B

theorem trace (L : Input n s → Fin n → X) (hl : Separates L)
    (e : Fin k ↪ Fin n) (B : Finset (Fin k → X)) :
    (miss L e B).card ≤ s^(n-k)*B.card := by
  let V := (Set.range e)ᶜ
  let F (p : ↥(miss L e B)) : (↥V → Fin s) × ↥B :=
    (fun i => p.val i,⟨_,(mem_filter.mp p.property).2⟩)
  have hi : Function.Injective F := by
    intro x y he
    apply Subtype.ext
    by_contra hn
    obtain ⟨i,hi,h⟩ := hl _ _ hn
    by_cases hh : i ∈ Set.range e
    · obtain ⟨j,rfl⟩ := hh
      exact h (congrFun (congrArg (fun z : (↥V → Fin s) × ↥B => z.2.val) he) j)
    exact hi (congrFun (congrArg Prod.fst he) (⟨i,hh⟩ : ↥V))
  have hc : Fintype.card ↥V = n-k := by
    unfold V
    rw [Fintype.card_compl_set,Set.card_range_of_injective e.injective,
      Fintype.card_fin,Fintype.card_fin]
  simpa only [Fintype.card_prod,Fintype.card_fun,hc,Fintype.card_fin,Fintype.card_coe] using
    Fintype.card_le_of_injective _ hi

theorem avoid (L : Input n s → Fin n → X) (hl : Separates L)
    (B : Finset (Fin k → X)) (hs : 0 < s) (hk : k ≤ n) (hh : n^k*B.card < s^k) :
    ∃ p, ∀ e : Fin k ↪ Fin n, L p ∘ e ∉ B := by
  have hi : Fintype.card (Fin k ↪ Fin n) ≤ n^k := by
    have h := Fintype.card_le_of_injective
      (fun e : Fin k ↪ Fin n => (e : Fin k → Fin n))
      (fun _ _ h => Function.Embedding.ext (congrFun h))
    simpa [Fintype.card_fun] using h
  let T := univ.biUnion fun e => miss L e B
  have ht : T.card < s^n := by
    apply (card_biUnion_le_card_mul _ _ _ fun i _ => trace L hl i B).trans_lt
    rw [card_univ,mul_left_comm]
    have hu := (Nat.mul_le_mul_right _ hi).trans_lt hh
    exact (Nat.mul_lt_mul_of_pos_left hu (pow_pos hs _)).trans_eq (Nat.pow_sub_mul_pow _ hk)
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (Tᶜ).card by
    rw [card_compl,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    exact Nat.sub_pos_of_lt ht)
  exact ⟨p,fun e h => mem_compl.mp hp (mem_biUnion.mpr
    ⟨e,mem_univ _,mem_filter.mpr ⟨mem_univ _,h⟩⟩)⟩

end LogRank.SpanList
