module

public import LogRank.PeriodPolynomial

/-! Completion of the column side on a full cube, allowing arbitrary new columns at bounded real rank. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Periods

open Finset Matrix Compression Moment
open scoped Classical
variable {X Y : Type} {n k p q t : ℕ}

open LogRankConjecture
variable [Fintype X] [Fintype Y] {f : X → Y → Bool} {c d : ℕ}

variable {Z : Type} [Fintype Z]

def Pack (Z : Type) [Fintype Z] (f : X → Y → Bool) (k : ℕ) :=
  ∃ (g : X → Spread.Word Z → Bool) (e : Y → Spread.Word Z),
    (∀ x y, g x (e y) = f x y) ∧ (bitMatrix g).rank ≤ 2^k ∧
    Fintype.card (Spread.Word Z) ≤ 2^k * (visible g k).card

def Realized (f : X → Y → Bool) (k : ℕ) := ∃ n : ℕ, Pack (Fin n) f k

omit [Fintype Y] in
theorem Pack.compute (h : Pack Z f k) : Computes f (total k) := by
  obtain ⟨g,e,he,hr,hc⟩ := h
  have ht := (visible_protocol hc hr).pullInputs id e
  rw [show height (2^k) = k+1 by rw [height,Nat.log_pow (by decide)]] at ht
  have hh : (fun x y => g (id x) (e y)) = f := funext fun x => funext (he x)
  rw [hh] at ht
  exact ht

theorem pad (Y : Type) [Fintype Y] :
    Nonempty (Y ↪ Spread.Word (Fin (Fintype.card Y))) := by
  apply Function.Embedding.nonempty_of_card_le
  simp only [Spread.Word,Fintype.card_fun,Fintype.card_fin,ZMod.card]
  exact Nat.lt_two_pow_self.le

theorem pack [Nonempty Y] (e : Y ↪ Spread.Word Z) (hc : Computes f c)
    (hr : (bitMatrix f).rank ≤ 2^k) (hk : c+c ≤ k) : Pack Z f k := by
  let q := Function.invFun e
  let g := fun x y => f x (q y)
  have hg : Computes g c := hc.pullInputs id q
  refine ⟨g,e,fun x y => congrArg (f x) (Function.leftInverse_invFun e.injective _),
    (rank_pullInputs f id q).trans hr,?_⟩
  have he : visible g k = univ := by
    apply eq_univ_of_forall
    intro a
    refine mem_filter.mpr ⟨mem_univ _,(seen_iff _ _).mpr ⟨false,?_⟩⟩
    exact ((public_change hg (a+·)).weaken hk).covers false
  rw [he,card_univ]
  exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)

omit [Fintype Y] in
theorem Realized.compute (h : Realized f k) : Computes f (total k) := by
  obtain ⟨_,h⟩ := h
  exact h.compute

theorem realize [Nonempty Y] (hc : Computes f c)
    (hr : (bitMatrix f).rank ≤ 2^k) (hk : c+c ≤ k) : Realized f k := by
  obtain ⟨e⟩ := pad Y
  exact ⟨_,pack e hc hr hk⟩

end LogRank.Periods
