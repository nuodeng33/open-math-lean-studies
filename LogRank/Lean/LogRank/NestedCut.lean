module

public import LogRank.NestedCost

/-! Control every zero rectangle across all sublists using the same p membership coordinates. -/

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

/-- A zero rectangle separates all its left and right membership labels
by one cut of the original p vertices, independently of any padding. -/
def across (K : Finset (Fin p)) : Finset Z :=
  univ.filter fun z => (∀ i ∈ P.L z, i ∈ K) ∧ ∀ i ∈ P.B z, i ∉ K

theorem cut_small (K : Finset (Fin p)) :
    2^price a*(across P K).card < Fintype.card Z := by
  apply P.rare.thin
  intro x hx y hy
  have hl := (mem_filter.mp hx).2.1
  have hr := (mem_filter.mp hy).2.2
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨i,hi,hj⟩ := (P.one.accept x y).mp h
  exact hr i hj (hl i hi)

def limit (p a : ℕ) := p / (15*a+20)

def excess (P : Source Z p a) (w : Fin (2^a) → Z) :=
  ∃ (K : Finset (Fin p)) (e : Fin (limit p a + 1) ↪ Fin (2^a)),
    ∀ i, w (e i) ∈ across P K

def crowded := univ.filter (excess P)

theorem cut_codes (p a : ℕ) :
    let k := limit p a + 1
    4 * Fintype.card (Finset (Fin p) × (Fin k ↪ Fin (2^a))) ≤ (2^price a)^k := by
  intro k
  have hv : p < k*(15*a+20) :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < 15*a+20)).mp (Nat.lt_succ_self _)
  have hk : 0 < k := Nat.succ_pos _
  rw [Fintype.card_prod,Fintype.card_finset,Fintype.card_fin]
  apply (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left _ (Sample.card_emb_le k (2^a)))).trans
  rw [show 4 = (2:ℕ)^2 by decide,← pow_mul,← pow_add,← pow_add,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  unfold price
  rw [mul_add, mul_comm k 20, mul_left_comm, mul_comm k a] at hv
  rw [add_mul,mul_assoc]
  omega

theorem crowded_rare [Nonempty Z] :
    4*(crowded P).card < Fintype.card Z^(2^a) := by
  by_contra! hv
  let k := limit p a + 1
  have hn := card_pos.mp (Nat.pos_of_mul_pos_left
    ((pow_pos (Fintype.card_pos (α := Z)) _).trans_le hv))
  obtain ⟨⟨K,e⟩,U,_,hu,hq⟩ := Sample.fix_code _ hn
    (fun z : Finset (Fin p) × (Fin k ↪ Fin (2^a)) =>
      fun w => ∀ i, w (z.2 i) ∈ across P z.1) (by
        intro w j
        obtain ⟨K,e,h⟩ := (mem_filter.mp j).2
        exact ⟨(K,e),h⟩)
  have hs : Fintype.card Z^(2^a) ≤ (2^price a)^k*U.card := by
    apply (hv.trans (Nat.mul_le_mul_left _ hu)).trans
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (cut_codes _ _)
  obtain ⟨_,T,hT,ht⟩ := Sample.leave e U hs
  apply (cut_small P K).not_ge
  apply Sample.product_lower (Nat.succ_pos _) _ _ hT le_rfl
  intro w j i
  obtain ⟨x,hx,he,_⟩ := ht _ j
  rw [← he]
  exact hq _ hx _

end LogRank.Nested
