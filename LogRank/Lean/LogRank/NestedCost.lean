module

public import LogRank.NestedSets

/-! A single exceptional family across all input lengths, all prescribed ranks and all ordered sublists. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Nested

open Finset Matrix LogRankConjecture
open scoped Classical
open Tally
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {N a p u g s : ℕ}

variable [Fintype Z] (P : Source Z p a)

abbrev Index (a : ℕ) := Fin (a+1) × Fin (2^a+1) × Fin (2^a+1)

def Short (P : Source Z p a) (w : Fin (2^a) → Z) :=
  ∃ (n r m : ℕ) (q : Shape a p n r m) (e : Fin m ↪ Fin (2^a)),
    Computes (sample P q.low (w ∘ e)) n

def cheap := univ.filter (Short P)

theorem codes (a : ℕ) : Fintype.card (Index a) ≤ 2^(3*a+3) := by
  have hu : a+1 ≤ 2^(a+1) := Nat.succ_le_of_lt
    ((Nat.lt_two_pow_self (n := a)).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have hv : 2^a+1 ≤ 2^(a+1) := by
    rw [pow_succ]
    have : 0 < 2^a := by positivity
    omega
  simp only [Index,Fintype.card_prod,Fintype.card_fin]
  apply (Nat.mul_le_mul hu (Nat.mul_le_mul hv hv)).trans_eq
  rw [← pow_add,← pow_add]
  congr 1
  omega

theorem short_rare [Nonempty Z] : 4*(cheap P).card < Fintype.card Z^(2^a) := by
  by_contra! hv
  let Q (x : Index a) (w : Fin (2^a) → Z) :=
    ∃ (q : Shape a p x.1.val x.2.1.val x.2.2.val) (e : Fin x.2.2.val ↪ Fin (2^a)),
      Computes (sample P q.low (w ∘ e)) x.1.val
  have hn := card_pos.mp (Nat.pos_of_mul_pos_left
    ((pow_pos (Fintype.card_pos (α := Z)) _).trans_le hv))
  obtain ⟨⟨n,r,m⟩,U,_,hu,hq⟩ := Sample.fix_code _ hn Q (by
    intro w j
    obtain ⟨n,r,m,q,e,he⟩ := (mem_filter.mp j).2
    have hx := q.bound
    exact ⟨⟨⟨n,Nat.lt_succ_of_le q.len⟩,⟨r,by omega⟩,⟨m,by omega⟩⟩,q,e,he⟩)
  have hw := survive hn hu
  obtain ⟨w,hw'⟩ := hw
  obtain ⟨q,_⟩ := hq _ hw'
  obtain ⟨e,V,_,ht,hg⟩ := Sample.fix_code U ⟨w,hw'⟩
    (fun e : Fin m.val ↪ Fin (2^a) => fun z => Computes (sample P q.low (z ∘ e)) n.val)
    (by intro z j;obtain ⟨_,he⟩ := hq _ j;exact he)
  have hs : Fintype.card Z^(2^a) ≤ 2^(3*a+5+a*m.val)*V.card := by
    apply (hv.trans (Nat.mul_le_mul_left _ (hu.trans
      (Nat.mul_le_mul (codes _) (ht.trans (Nat.mul_le_mul_right _
        (Sample.card_emb_le _ _))))))).trans_eq
    rw [← mul_assoc _ _ V.card,← pow_mul,← pow_add,← mul_assoc,
      show 4 = (2:ℕ)^2 by decide,← pow_add]
    congr 2
    omega
  obtain ⟨_,T,hT,hv'⟩ := Sample.leave e V hs
  apply scarce P q hT
  intro z hz
  obtain ⟨x,hx,he,_⟩ := hv' _ hz
  rw [← he]
  exact hg _ hx

end LogRank.Nested
