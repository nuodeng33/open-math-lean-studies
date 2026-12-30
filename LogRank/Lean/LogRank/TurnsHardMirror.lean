module

public import LogRank.TurnsHardLoss

/-! Put a hard table and its transpose on opposite sides of a symmetric
table. One extra bit chooses the orientation in the unrestricted protocol. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Turns

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y : Type} {k N r d : ℕ} {f : X → Y → Bool} {l : List ℕ}

def pairedTable (f : X → Y → Bool) : (X ⊕ Y) → (X ⊕ Y) → Bool
  | .inl x, .inr y => f x y
  | .inr y, .inl x => f x y
  | _, _ => false

theorem paired_symmetric (f : X → Y → Bool) :
    Function.swap (pairedTable f) = pairedTable f := by
  funext x y
  cases x <;> cases y <;> rfl

theorem PaddedIdentity.paired (h : PaddedIdentity f r) :
    PaddedIdentity (pairedTable f) (2*r) := by
  obtain ⟨x,hx⟩ := h.row
  obtain ⟨I,_,p,q,hi,he⟩ := h.minor
  let a : I ⊕ I → X ⊕ Y := Sum.elim (.inl ∘ p) (.inr ∘ q)
  let b : I ⊕ I → X ⊕ Y := Sum.elim (.inr ∘ q) (.inl ∘ p)
  refine ⟨⟨.inl x,?_⟩,⟨.inl x,?_⟩,I ⊕ I,inferInstance,a,b,?_,?_⟩
  · rintro (u|v) <;> simp [pairedTable,hx]
  · rintro (u|v) <;> simp [pairedTable,hx]
  · rw [Fintype.card_sum,hi,two_mul]
  rintro (i|i) (j|j) <;> simp [a,b,pairedTable,he,eq_comm]

theorem paired_rank [Fintype X] [Fintype Y] (h : PaddedIdentity f r)
    (hr : (commMatrix f).rank = r) :
    (commMatrix (pairedTable f)).rank = 2*r := by
  obtain ⟨x,hx⟩ := h.row
  obtain ⟨y,hy⟩ := h.col
  let p : X ⊕ Y → X := Sum.elim id (fun _ => x)
  let q : X ⊕ Y → Y := Sum.elim (fun _ => y) id
  let A := (commMatrix f).submatrix p q
  have he : commMatrix (pairedTable f) = A - (-Aᵀ) := by
    ext u v
    cases u <;> cases v <;> simp [pairedTable,A,p,q,commMatrix,hx,hy] <;> rfl
  have ha : A.rank ≤ r := (rank_submatrix_le _ _ _).trans_eq hr
  have hb : (-Aᵀ).rank ≤ A.rank := by simpa using rank_sub 0 Aᵀ
  refine le_antisymm ?_ h.paired.rank
  rw [he,two_mul]
  exact (rank_sub _ _).trans (Nat.add_le_add ha (hb.trans ha))

theorem paired_computes (h : PaddedIdentity f r) (hc : Computes f d) :
    Computes (pairedTable f) (d+1) := by
  obtain ⟨x,hx⟩ := h.row
  obtain ⟨y,hy⟩ := h.col
  let p : X ⊕ Y → X := Sum.elim id (fun _ => x)
  let q : X ⊕ Y → Y := Sum.elim (fun _ => y) id
  obtain ⟨P,hP,hp⟩ := hc.pullInputs p q
  obtain ⟨Q,hQ,hq⟩ := (hc.pullInputs p q).swap
  let first : X ⊕ Y → Bool := Sum.elim (fun _ => false) (fun _ => true)
  refine ⟨Protocol.sendLeft first (fun b => if b then Q else P),?_,?_⟩
  · funext u v
    cases u <;> cases v <;> simp [Protocol.eval,first,hP,hQ,Function.swap,p,q,pairedTable,hx,hy]
  simp only [Protocol.depth,Bool.false_eq_true,ite_false,ite_true]
  omega

theorem paired_pull (hp : Play l (pairedTable f) ∨ Play l (Function.swap (pairedTable f))) :
    Play l f := by
  rw [paired_symmetric] at hp
  exact (hp.elim id id).pull Sum.inl Sum.inr

end LogRank.Turns
