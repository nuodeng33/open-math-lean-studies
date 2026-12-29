module

public import LogRank.NestedCut

/-! Count collisions on either side against other entries or prescribed singleton labels. -/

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

def side (t : Bool) := if t then P.L else P.B

theorem tiny (t : Bool) (S : Set (Fin p)) :
    2^price a*(univ.filter (fun z => side P t z = S)).card < Fintype.card Z := by
  apply P.rare.thin
  intro x hx y hy
  have he := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  cases t with
  | false =>
    change P.B x = P.B y at he
    exact (show decide (∃ i, i ∈ P.L x ∧ i ∈ P.B y) =
      decide (∃ i, i ∈ P.L x ∧ i ∈ P.B x) by rw [he]).trans (P.rare.diag x)
  | true =>
    change P.L x = P.L y at he
    exact (show decide (∃ i, i ∈ P.L x ∧ i ∈ P.B y) =
      decide (∃ i, i ∈ P.L y ∧ i ∈ P.B y) by rw [he]).trans (P.rare.diag y)

abbrev Clash (p a : ℕ) := Bool × Fin (2^a) × (Fin (2^a) ⊕ Fin p)

def conflict (t : Bool) (i : Fin (2^a)) (j : Fin (2^a) ⊕ Fin p) (w : Fin (2^a) → Z) :=
  match j with
  | .inl v => i ≠ v ∧ side P t (w i) = side P t (w v)
  | .inr v => side P t (w i) = {v}

def copies := univ.filter fun w =>
  ∃ z : Clash p a, conflict P z.1 z.2.1 z.2.2 w

theorem clash_codes (hp : p ≤ 2^a) :
    4*Fintype.card (Clash p a) ≤ 2^price a := by
  simp only [Clash,Fintype.card_prod,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin]
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left hp _)))).trans ?_
  rw [← two_mul,show 4 = (2:ℕ)^2 by decide,
    ← pow_succ' _ a,← pow_add,← pow_succ',← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold price;omega)

theorem copies_rare [Nonempty Z] (hp : p ≤ 2^a) :
    4*(copies P).card < Fintype.card Z^(2^a) := by
  by_contra! hv
  have hn := card_pos.mp (Nat.pos_of_mul_pos_left
    ((pow_pos (Fintype.card_pos (α := Z)) _).trans_le hv))
  obtain ⟨⟨t,i,j⟩,U,_,hu,hq⟩ := Sample.fix_code _ hn
    (fun z : Clash p a => conflict P z.1 z.2.1 z.2.2)
    (fun _ j => (mem_filter.mp j).2)
  have hs : Fintype.card Z^(2^a) ≤ 2^price a*U.card := by
    apply (hv.trans (Nat.mul_le_mul_left _ hu)).trans
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (clash_codes hp)
  let e : Fin 1 ↪ Fin (2^a) := ⟨fun _ => i,fun x y _ => Subsingleton.elim x y⟩
  obtain ⟨z,T,hT,ht⟩ := Sample.leave e U hs
  let S := Sum.elim (fun v => side P t (z v)) (fun v => ({v} : Set (Fin p))) j
  apply (tiny P t S).not_ge
  apply Sample.product_lower (Nat.succ_pos _) _ _ hT (pow_one _).ge
  intro v j' k
  obtain ⟨w,hw,he,hf⟩ := ht _ j'
  rw [← he]
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  have hg : conflict P t i j w := hq _ hw
  cases j with
  | inl b =>
    have hne : b ∉ Set.range e := by
      rintro ⟨_,h⟩
      exact hg.1 h
    exact hg.2.trans (congrArg (side P t) (hf b hne))
  | inr b => exact hg

end LogRank.Nested
