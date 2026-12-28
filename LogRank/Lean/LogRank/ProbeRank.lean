module

public import LogRank.ProbeCliques

/-! A rank bound polynomial in the length and alphabet size.
No exponential factor comes from the arbitrary subsets in a probe. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Contexts.Probes

open Finset Address Selector
variable {J K : Type} [Fintype J] [Fintype K] [DecidableEq J]
  {n q s d m r : ℕ}

open Matrix

def blocked (x y : Point n q) :=
  (x.1 != y.1) && x.2.isLeft && y.2.isLeft

def miss (x y : Point n q) : Bool :=
  match x.2, y.2 with
  | .inl w, .inr (i,z) => (x.1 != y.1) && !z (w i)
  | _, _ => false

def emit (x : Point n q) (k : Bool × Fin n × Fin q) : ℝ :=
  match x.2 with
  | .inl w => if x.1 = k.1 ∧ w k.2.1 = k.2.2 then 1 else 0
  | .inr _ => 0

def collect (k : Bool × Fin n × Fin q) (y : Point n q) : ℝ :=
  match y.2 with
  | .inl _ => 0
  | .inr (i,z) => if k.2.1 = i ∧ k.1 ≠ y.1 ∧ z k.2.2 = false then 1 else 0

theorem miss_rank (n q : ℕ) :
    (bitMatrix (miss (n := n) (q := q))).rank ≤ 2*(n*q) := by
  let A : Matrix (Point n q) (Bool × Fin n × Fin q) ℝ := Matrix.of emit
  let B : Matrix (Bool × Fin n × Fin q) (Point n q) ℝ := Matrix.of collect
  have he : bitMatrix miss = A * B := by
    ext x y
    obtain ⟨b,u⟩ := x
    obtain ⟨c,v⟩ := y
    rw [Matrix.mul_apply,Fintype.sum_prod_type]
    cases u <;> cases v <;>
      simp only [A,B,Matrix.of_apply,emit,collect,Fintype.sum_prod_type,ite_and,ite_mul,zero_mul,one_mul]
      <;> cases b <;> cases c <;> simp [miss]
  rw [he]
  exact (rank_mul_le_left _ _).trans (A.rank_le_card_width.trans
    (by simp))

theorem blocked_rank (n q : ℕ) :
    (bitMatrix (blocked (n := n) (q := q))).rank ≤ 2 := by
  let A : Matrix (Point n q) Bool ℝ :=
    Matrix.of fun x b => if x.2.isLeft ∧ x.1 = b then 1 else 0
  let B : Matrix Bool (Point n q) ℝ :=
    Matrix.of fun b y => if b ≠ y.1 ∧ y.2.isLeft then 1 else 0
  have he : bitMatrix blocked = A * B := by
    ext x y
    cases hv : y.2.isLeft <;> cases hx : x.1 <;> cases hy : y.1 <;> simp [blocked,A,B,Matrix.mul_apply,hx,hy,hv]
  rw [he]
  exact (rank_mul_le_left _ _).trans (A.rank_le_card_width.trans (by simp))

theorem rank_graph (n q : ℕ) :
    (bitMatrix (graph (n := n) (q := q))).rank ≤ 4*(n*q)+3 := by
  let U := vecMulVec (fun _ : Point n q => (1:ℝ)) (fun _ : Point n q => (1:ℝ))
  let T := bitMatrix (miss (n := n) (q := q))
  have he : bitMatrix graph = U - bitMatrix blocked - T - Tᵀ := by
    ext x y
    obtain ⟨b,u⟩ := x
    obtain ⟨c,v⟩ := y
    cases u <;> cases v <;> cases b <;> cases c <;>
      simp [graph,across,blocked,miss,T,U,vecMulVec_apply] <;> split_ifs <;> simp_all
  rw [he]
  have ht : T.rank ≤ 2*(n*q) := miss_rank _ _
  apply (rank_sub _ _).trans
  rw [rank_transpose]
  have hu : U.rank ≤ 1 := rank_vecMulVec_le _ _
  have hv := (rank_sub U (bitMatrix blocked)).trans (Nat.add_le_add hu (blocked_rank n q))
  have hw := (rank_sub _ T).trans (Nat.add_le_add hv ht)
  omega

end LogRank.Contexts.Probes
