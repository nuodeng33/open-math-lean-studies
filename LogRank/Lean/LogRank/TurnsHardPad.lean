module

public import LogRank.TurnsHardBoth

/-! Padding by an identity block permits every sufficiently large exact
rank, without losing the original hard submatrix. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Turns

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X : Type} {r d n : ℕ} {f : X → X → Bool}

def padRank (n : ℕ) (f : X → X → Bool) : (X ⊕ Fin n) → (X ⊕ Fin n) → Bool
  | .inl x, .inl y => f x y
  | .inr i, .inr j => decide (i = j)
  | _, _ => false

theorem pad_symmetric (n : ℕ) (hf : Function.swap f = f) :
    Function.swap (padRank n f) = padRank n f := by
  funext x y
  cases x <;> cases y
  · exact congrFun (congrFun hf _) _
  · rfl
  · rfl
  simp [Function.swap,padRank,eq_comm]

theorem PaddedIdentity.pad (h : PaddedIdentity f r) (n : ℕ) :
    PaddedIdentity (padRank n f) (r+n) := by
  obtain ⟨x,hx⟩ := h.row
  obtain ⟨y,hy⟩ := h.col
  obtain ⟨I,_,p,q,hi,he⟩ := h.minor
  let a : I ⊕ Fin n → X ⊕ Fin n := Sum.elim (Sum.inl ∘ p) Sum.inr
  let b : I ⊕ Fin n → X ⊕ Fin n := Sum.elim (Sum.inl ∘ q) Sum.inr
  refine ⟨⟨.inl x,?_⟩,⟨.inl y,?_⟩,I ⊕ Fin n,inferInstance,a,b,?_,?_⟩
  · rintro (u|v) <;> simp [padRank,hx]
  · rintro (u|v) <;> simp [padRank,hy]
  · rw [Fintype.card_sum,hi,Fintype.card_fin]
  rintro (i|i) (j|j) <;> simp [a,b,padRank,he]

theorem pad_rank [Fintype X] (h : PaddedIdentity f r)
    (hr : (commMatrix f).rank = r) (n : ℕ) :
    (commMatrix (padRank n f)).rank = r+n := by
  obtain ⟨x,hx⟩ := h.row
  obtain ⟨y,hy⟩ := h.col
  let p : X ⊕ Fin n → X := Sum.elim id (fun _ => x)
  let q : X ⊕ Fin n → X := Sum.elim id (fun _ => y)
  let A := (commMatrix f).submatrix p q
  let B : Matrix (X ⊕ Fin n) (Fin n) ℝ := Matrix.of fun u j => if u = Sum.inr j then 1 else 0
  have he : commMatrix (padRank n f) = A - (-(B * Bᵀ)) := by
    ext u v
    cases u <;> cases v <;>
      simp [padRank,A,p,q,B,commMatrix,hx,hy,Matrix.mul_apply]
    rfl
  have ha : A.rank ≤ r := (rank_submatrix_le _ _ _).trans_eq hr
  have hb : (-(B * Bᵀ)).rank ≤ (B * Bᵀ).rank := by simpa using rank_sub 0 (B * Bᵀ)
  refine le_antisymm ?_ (h.pad n).rank
  rw [he]
  exact (rank_sub _ _).trans (Nat.add_le_add ha (hb.trans
    ((rank_mul_le_left _ _).trans (B.rank_le_card_width.trans_eq (Fintype.card_fin _)))))

theorem pad_computes (h : PaddedIdentity f r) (hc : Computes f d)
    {t : ℕ} (hn : n+1 ≤ 2^t) :
    Computes (padRank n f) (max d (t+1)+1) := by
  obtain ⟨x,hx⟩ := h.row
  obtain ⟨y,hy⟩ := h.col
  let p : X ⊕ Fin n → X := Sum.elim id (fun _ => x)
  let q : X ⊕ Fin n → X := Sum.elim id (fun _ => y)
  let tag : X ⊕ Fin n → Option (Fin n) := Sum.elim (fun _ => none) some
  let test (a : Option (Fin n)) (v : X ⊕ Fin n) := decide (a = tag v)
  have hw : Fintype.card (Option (Fin n)) ≤ 2^t := by simpa using hn
  obtain ⟨P,hP,hp⟩ := hc.pullInputs p q
  obtain ⟨Q,hQ,hq⟩ := (computes_direct hw test).pullInputs tag id
  let first : X ⊕ Fin n → Bool := Sum.elim (fun _ => false) (fun _ => true)
  refine ⟨Protocol.sendLeft first (fun b => if b then Q else P),?_,?_⟩
  · funext u v
    cases u <;> cases v <;> simp [Protocol.eval,first,hP,hQ,p,q,padRank,hy,test,tag]
  simp only [Protocol.depth,Bool.false_eq_true,ite_false,ite_true]
  omega

end LogRank.Turns
