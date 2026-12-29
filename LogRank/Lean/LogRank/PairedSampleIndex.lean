module

public import LogRank.PairedSampleSparse

/-! A common selection bound for all parameter choices and all ordered sublists. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PairedSample

open Finset Matrix LogRankConjecture
open scoped Classical
open Tally
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {N a p u g s : ℕ}

variable [Fintype Z] [Nonempty Z]

/-- A property of lists with a short description of its failure. -/
def faults (Z : Type) [Fintype Z] (a : ℕ)
    (P : (x : Nested.Index a) → (Fin x.2.2.val → Z) → Prop) : Words Z (2^a) :=
  univ.filter fun w => ∃ (x : Nested.Index a) (i : Fin x.2.2.val ↪ Fin (2^a)),
    P x (w ∘ i)

omit [Nonempty Z] in
theorem into_faults {P : (x : Nested.Index a) → (Fin x.2.2.val → Z) → Prop}
    {w : Fin (2^a) → Z}
    (h : ∃ (x : Nested.Index a) (i : Fin x.2.2.val ↪ Fin (2^a)), P x (w ∘ i)) :
    w ∈ faults Z a P := mem_filter.mpr ⟨mem_univ _,h⟩

/-- A simultaneous test over three integer parameters and all ordered
sublists. The last parameter specifies the sublist length. -/
theorem all_lists (a : ℕ)
    (P : (x : Nested.Index a) → (Fin x.2.2.val → Z) → Prop)
    (h : ∀ x, ∀ W : Words Z x.2.2.val,
      Fintype.card Z^x.2.2.val ≤ 2^(3*a+5+a*x.2.2.val)*W.card →
      (∀ w ∈ W, P x w) → False) : 4*(faults Z a P).card < Fintype.card Z^(2^a) := by
  by_contra! hv
  let Q (x : Nested.Index a) (w : Fin (2^a) → Z) :=
    ∃ i : Fin x.2.2.val ↪ Fin (2^a), P x (w ∘ i)
  have hn := card_pos.mp (Nat.pos_of_mul_pos_left
    ((pow_pos (Fintype.card_pos (α := Z)) _).trans_le hv))
  obtain ⟨x,U,_,hu,hq⟩ := Sample.fix_code _ hn Q (fun _ j => (mem_filter.mp j).2)
  obtain ⟨i,V,_,ht,hg⟩ := Sample.fix_code U (survive hn hu)
    (fun i : Fin x.2.2.val ↪ Fin (2^a) => fun z => P x (z ∘ i)) hq
  have hs : Fintype.card Z^(2^a) ≤ 2^(3*a+5+a*x.2.2.val)*V.card := by
    apply (hv.trans (Nat.mul_le_mul_left _ (hu.trans
      (Nat.mul_le_mul (Nested.codes _) (ht.trans (Nat.mul_le_mul_right _
        (Sample.card_emb_le _ _))))))).trans_eq
    rw [← mul_assoc _ _ V.card,← pow_mul,← pow_add,← mul_assoc,
      show 4 = (2:ℕ)^2 by decide,← pow_add]
    congr 2
    omega
  obtain ⟨_,T,hT,hv'⟩ := Sample.leave i V hs
  apply h x T hT
  intro z hz
  obtain ⟨y,hy,he,_⟩ := hv' _ hz
  rw [← he]
  exact hg _ hy

end LogRank.PairedSample
