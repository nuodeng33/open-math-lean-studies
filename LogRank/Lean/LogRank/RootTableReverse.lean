module

public import LogRank.RootTableSurvive

/-! A short protocol contradicts persistence inside any nonempty parent rectangle. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RootTable

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open PairLaw RootSelect Real
variable {t c s ε δ l : ℝ}

variable {f : X → Y → Bool}

theorem of_short {A : Finset X} {B : Finset Y} (hk : 3072 ≤ k)
    (hf : Computes f m) (hm : m < k) :
    ¬ Persistent f A B k := by
  rintro ⟨hA,hB,ha⟩
  obtain ⟨U,hu,V,hv,h₁,h₂,b,hb⟩ :=
    large_block_of_covers (by positivity : 0 < 2^m)
      (hf.covers false) (hf.covers true) A B
  have hpow : 2^m+2^m ≤ 2^k := by
    rw [← Nat.mul_two,← pow_succ]
    exact Nat.pow_le_pow_right (by decide) hm
  let _ := (Finset.card_pos.mp (Nat.pos_of_mul_pos_left
    (hA.card_pos.trans_le h₁))).to_subtype
  let _ := (Finset.card_pos.mp (Nat.pos_of_mul_pos_left
    (hB.card_pos.trans_le h₂))).to_subtype
  have h := (ha U hu V hv (h₁.trans (Nat.mul_le_mul_right _ hpow))
    (h₂.trans (Nat.mul_le_mul_right _ hpow))).1
  apply monochrome hk (by omega : 512 ≤ k) (a := if b then -1 else 1) _ h
  intro i j
  simp only [Paths.signed,of_apply,block,hb _ i.property _ j.property]

theorem Persistent.cost [Fintype X] {A : Finset X} {B : Finset Y}
    (h : Persistent f A B k) (hk : 3072 ≤ k) : k ≤ detCommComplexity f :=
  le_of_not_gt fun hn => of_short hk ((computes_iff f).mpr le_rfl) hn h

end LogRank.RootTable
