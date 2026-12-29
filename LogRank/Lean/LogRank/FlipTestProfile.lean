module

public import LogRank.FlipTestSample
public import LogRank.FlipTestParity

/-! Every mask of small binary rank can be tabulated on the two private profiles. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FlipTest

open Finset Matrix LogRankConjecture
open scoped Classical
open Tally PairedSample
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {N a p u g s : ℕ}

variable [Fintype X] [Fintype Y] {F G : X → Y → Bool}

theorem code (H : X → Y → Bool) (hr : (parity H).rank ≤ d) :
    ∃ (V : Grid d) (u : X → Fin (2^d)) (v : Y → Fin (2^d)),
      ∀ x y, V (u x) (v y) = H x y := by
  have ht : (parity (Function.swap H)).rank = (parity H).rank := Matrix.rank_transpose _
  have hl := (parity_rows H).trans (Nat.pow_le_pow_right (by decide : 0 < 2) hr)
  have hb := (parity_rows (Function.swap H)).trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (ht.trans_le hr))
  obtain ⟨l⟩ := Function.Embedding.nonempty_of_card_le (α := Set.range H) (β := Fin (2^d))
    (by rwa [Fintype.card_fin])
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Set.range (Function.swap H))
    (β := Fin (2^d)) (by rwa [Fintype.card_fin])
  let u := l ∘ Set.rangeFactorization H
  let v := e ∘ Set.rangeFactorization (Function.swap H)
  let V (i j : Fin (2^d)) := decide (∃ x y, u x = i ∧ v y = j ∧ H x y = true)
  refine ⟨V,u,v,fun x y => Bool.eq_iff_iff.mpr ?_⟩
  unfold V
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨i,j,hi,hj,he⟩
    have h₁ : H i = H x := congrArg Subtype.val (l.injective hi)
    have h₂ : Function.swap H j = Function.swap H y := congrArg Subtype.val (e.injective hj)
    rw [h₁,show H x j = H x y from congrFun h₂ x] at he
    exact he
  exact fun h => ⟨x,y,rfl,rfl,h⟩

theorem represent (h : (parity (fun x y => F x y ^^ G x y)).rank ≤ d) :
    ∃ (V : Grid d) (u : X → Fin (2^d)) (v : Y → Fin (2^d)),
      G = mask F V u v := by
  obtain ⟨V,u,v,he⟩ := code _ h
  refine ⟨V,u,v,?_⟩
  funext x y
  rw [mask,he]
  cases F x y <;> cases G x y <;> rfl

end LogRank.FlipTest
