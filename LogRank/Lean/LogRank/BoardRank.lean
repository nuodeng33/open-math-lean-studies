module

public import LogRank.MotionPolynomial

/-! Four private inputs and a word of selectors. The ordinary rank increases by at most a factor of four times the word length. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Switchboard

open Finset Matrix Module LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s a b c d h k n r : ℕ}


abbrev Row (s : ℕ) (X : Type) := Fin s × (Fin 4 → X)
abbrev Col (s : ℕ) (Y : Type) := (Fin s → Fin 4) × Y

def board (s : ℕ) (f : X → Y → Bool) (u : Row s X) (v : Col s Y) := f (u.2 (v.1 u.1)) v.2

theorem rank_total [Fintype X] [Fintype Y] (M : I → Matrix X Y ℝ)
    (V : Finset I) (h : ∀ i, (M i).rank ≤ r) :
    (∑ i ∈ V, M i).rank ≤ V.card * r := by
  induction V using Finset.induction_on with
  | empty => simp
  | @insert i V hi ih =>
    rw [sum_insert hi,card_insert_of_notMem hi,Nat.succ_mul,add_comm]
    have ht := rank_sub (∑ j ∈ V, M j) (-M i)
    have hn := rank_sub 0 (M i)
    rw [zero_sub,rank_zero,zero_add] at hn
    rw [sub_neg_eq_add] at ht
    exact ht.trans (Nat.add_le_add ih (hn.trans (h _)))

def block (s : ℕ) (f : X → Y → Bool) (a : Fin s × Fin 4) :=
  let R := diagonal (fun u : Row s X => if u.1 = a.1 then (1:ℝ) else 0)
  let C := diagonal (fun v : Col s Y => if v.1 a.1 = a.2 then (1:ℝ) else 0)
  Matrix.of fun u v => R u u * bitMatrix f (u.2 a.2) v.2 * C v v

variable [Fintype X] [Fintype Y]

theorem rank_block (s : ℕ) (f : X → Y → Bool) (a : Fin s × Fin 4) :
    (block s f a).rank ≤ (bitMatrix f).rank := by
  let R := diagonal (fun u : Row s X => if u.1 = a.1 then (1:ℝ) else 0)
  let C := diagonal (fun v : Col s Y => if v.1 a.1 = a.2 then (1:ℝ) else 0)
  let M := (bitMatrix f).submatrix (fun u : Row s X => u.2 a.2) (Prod.snd : Col s Y → Y)
  have he : block s f a = R * M * C := by
    ext i j
    simp [block,R,C,M,mul_diagonal,diagonal_mul]
  rw [he]
  exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans
    (rank_submatrix_le _ _ _))

theorem rank_board (s : ℕ) (f : X → Y → Bool) :
    (bitMatrix (board s f)).rank ≤ s*4*(bitMatrix f).rank := by
  have he : bitMatrix (board s f) = ∑ i, block s f i := by
    ext u v
    rw [Matrix.sum_apply,Fintype.sum_prod_type]
    rw [sum_eq_single_of_mem u.1 (mem_univ _)]
    · simp [block,board,mul_ite]
      rfl
    intro j _ hj
    simp [block,Ne.symm hj]
  rw [he]
  simpa only [card_univ,Fintype.card_prod,Fintype.card_fin] using
    rank_total _ univ (rank_block s f)

omit [Fintype X] in
theorem sub_board (hs : 0 < s) (f : X → Y → Bool) :
    (bitMatrix f).rank ≤ (bitMatrix (board s f)).rank :=
  rank_pullInputs (board s f) (fun x => (⟨0,hs⟩,fun _ => x)) (fun y => (fun _ => 0,y))

end LogRank.Switchboard
