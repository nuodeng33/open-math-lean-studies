module

public import LogRank.FrontierPrice
public import LogRank.FrontierSelect

/-! One choice of original inputs simultaneously controls all sublists and all savings. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Frontier

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Sample
variable {a j s u v N L D : ℕ}


variable [Fintype X] [Nonempty X] [Fintype Y]

def Pass (M : Matrix X Y ℝ) (n a j : ℕ) : Prop :=
  ∀ c : ℕ, (lost n a+5)*a ≤ c*(a-j) →
    ∃ A : Finset X, Fintype.card X ≤ 2^c*A.card ∧
      (M.submatrix (Subtype.val : A → X) id).rank ≤ j

def Good (M : Matrix X Y ℝ) (x : Fin (2^n) → X) : Prop :=
  ∀ A : Finset (Fin (2^n)), n+1 ≤ A.card → rowRank M x A < A.card →
    Pass M n A.card (rowRank M x A)

theorem sample (M : Matrix X Y ℝ) (n : ℕ) :
    ∃ x : Fin (2^n) → X, Good M x := by
  by_contra! hh
  let P (u : Fin (2^n+1) × Fin (2^n+1)) (x : Fin (2^n) → X) :=
    n+1 ≤ u.1.val ∧ u.2.val < u.1.val ∧ ¬ Pass M n u.1.val u.2.val ∧
      ∃ A : Finset (Fin (2^n)), A.card = u.1.val ∧ rowRank M x A ≤ u.2.val
  have h (x : Fin (2^n) → X) (_ : x ∈ univ) : ∃ u, P u x := by
    have ha := hh x
    unfold Good at ha
    push Not at ha
    obtain ⟨A,h₁,h₂,h₃⟩ := ha
    have h₄ := (card_le_univ A).trans_eq (Fintype.card_fin _)
    exact ⟨(⟨A.card,by omega⟩,⟨rowRank M x A,by omega⟩),h₁,h₂,h₃,A,rfl,le_rfl⟩
  obtain ⟨⟨a,j⟩,S,_,hc,hS⟩ := fix_code univ univ_nonempty P h
  rw [card_univ,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hc
  obtain ⟨x,hx⟩ := card_pos.mp
    (Nat.pos_of_mul_pos_left ((Nat.pow_pos Fintype.card_pos).trans_le hc))
  obtain ⟨ha,hj,hp,_⟩ := hS x hx
  change j.val < a.val at hj
  change ¬ Pass M n a.val j.val at hp
  obtain ⟨T,ht,hd⟩ := select M S hc (a := a.val) (j := j.val) (fun z hz => (hS z hz).2.2.2)
  apply hp
  intro c he
  obtain ⟨A,hw,hk⟩ := flat M (by omega : 0 < a.val-j.val) T ht
    (price ha (Nat.le_of_lt_succ a.isLt) he) (by
      intro w hmem
      have := hd w hmem
      omega)
  exact ⟨A,hw,hk.trans (by omega)⟩

end LogRank.Frontier
