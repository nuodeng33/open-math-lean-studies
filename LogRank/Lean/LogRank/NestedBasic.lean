module

public import LogRank.TallyScale

/-! Test a paired list adjoining specified row and column labels. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Nested

open Finset Matrix LogRankConjecture
open scoped Classical
open Tally
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {N a p u g s : ℕ}

/-- A uniform source of hard zero cells, with multiplicities allowed. -/
structure Rare [Fintype Z] (f : Z → Z → Bool) (h : ℕ) : Prop where
  diag : ∀ z, f z z = false
  thin : ∀ S : Finset Z, (∀ x ∈ S, ∀ y ∈ S, f x y = false) →
    2^h*S.card < Fintype.card Z

/-- Actual, repeated list entries follow the fixed labels. -/
def inputs (u : Fin r → X) (l : Z → X) (w : Fin m → Z) : Fin r ⊕ Fin m → X :=
  Sum.elim u (l ∘ w)

def table (f : X → Y → Bool) (u : Fin r → X) (v : Fin r → Y)
    (l : Z → X) (e : Z → Y) (w : Fin m → Z) : Fin r ⊕ Fin m → Fin r ⊕ Fin m → Bool :=
  fun i j => f (inputs u l w i) (inputs v e w j)

variable {f : X → Y → Bool} {l : Z → X} {e : Z → Y}
  {i : Fin r → X} {j : Fin r → Y} {w : Fin m → Z}

def deck (i : Fin r → X) (l : Z → X) (hm : r+m ≤ 2^n) : Deck Z X m n :=
  ⟨univ.image i,l,Nat.le_trans (Nat.add_le_add_right
    (card_image_le.trans (by simp)) _) hm⟩

theorem represented (i : Fin r → X) (l : Z → X) (hm : r+m ≤ 2^n)
    (w : Fin m → Z) (x : ↥((deck i l hm).labels w)) :
    ∃ z, inputs i l w z = x.val := by
  obtain ⟨v,_,hv⟩ := mem_image.mp x.property
  cases v with
  | inl y =>
    obtain ⟨t,_,ht⟩ := mem_image.mp (show y.val ∈ univ.image i from y.property)
    exact ⟨.inl t,ht.trans hv⟩
  | inr s => exact ⟨.inr s,hv⟩

theorem patched (hm : r+m ≤ 2^n) (hp : Computes (table f i j l e w) n) :
    Relay.Patch f ((deck i l hm).labels w) ((deck j e hm).labels w) n := by
  choose u hu using represented i l hm w
  choose v hv using represented j e hm w
  have hh := hp.pullInputs u v
  simp only [table,hu,hv] at hh
  exact of_cut hh

theorem start_trace [Fintype Z] [Nonempty Z] {W : Words Z m}
    (hw : Fintype.card Z^m ≤ 2^b*W.card) :
    Trace univ W ∅ ∅ b 0 := by
  have hn : W.Nonempty := card_pos.mp
    (Nat.pos_of_mul_pos_left ((pow_pos (Fintype.card_pos (α := Z)) m).trans_le hw))
  exact ⟨subset_univ _,hn,Subset.rfl,by simp,
    fun _ h => False.elim (notMem_empty _ h),by simpa [mass] using hw⟩

end LogRank.Nested
