module

public import LogRank.ReferenceColumns

/-! Row-by-row selection from a menu of public dictionaries.
Count the menu once, even for arbitrarily many reference words. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Contexts

open Finset Orbit Address Profile
variable {X I Q K : Type} [DecidableEq I] [DecidableEq Q]
    {a : X → I → Q} {H : K → Finset I} {F : X → Finset I → Bool} {g : X → X → Bool}
    {m n d r t s R : ℕ}

variable {f : Finset I → Bool} {θ : X → I → Bool}

variable [Fintype X] [Fintype K]

theorem add_rank (A B : Matrix X K ℝ) : (A+B).rank ≤ A.rank + B.rank := by
  have hn : (-B).rank ≤ B.rank := by simpa using rank_sub 0 B
  rw [← sub_neg_eq_add]
  exact (rank_sub _ _).trans (Nat.add_le_add_left hn _)

theorem sum_rank (M : Fin n → Matrix X K ℝ) (hr : ∀ i, (M i).rank ≤ r)
    (s : Finset (Fin n)) : (∑ i ∈ s, M i).rank ≤ s.card * r := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,card_insert_of_notMem hi,Nat.succ_mul,Nat.add_comm (s.card*r) r]
    exact (add_rank _ _).trans (Nat.add_le_add (hr i) ih)

theorem combine (M : Fin n → Matrix X K ℝ) (w : X → Fin n)
    (hr : ∀ i, (M i).rank ≤ r) :
    (Matrix.of fun x k => M (w x) x k).rank ≤ n * r := by
  classical
  let D := fun (i : Fin n) => Matrix.diagonal (fun x => if w x = i then (1 : ℝ) else 0)
  have he : (Matrix.of fun x k => M (w x) x k) = ∑ i, D i * M i := by
    ext x k
    rw [Matrix.sum_apply]
    simp [D,Matrix.diagonal_mul]
  rw [he]
  simpa only [card_univ,Fintype.card_fin] using
    sum_rank _ (fun i => (Matrix.rank_mul_le_right (D i) (M i)).trans (hr i)) univ

variable [Fintype I] [Fintype Q]

def Supplied (a : X → I → Q) (θ : X → I → Bool) (n : ℕ) :=
  ∃ (D : Fin n → Lookup I Q) (w : X → Fin n), ∀ x i, θ x i = D (w x) i (a x i)

def testAt (D : Lookup I Q) (S : Finset I) : Lookup I Q :=
  fun i y => D i y != decide (i ∈ S)

omit [Fintype X] [DecidableEq Q] [Fintype Q] in
theorem supply_entry (D : Lookup I Q) {x : X} (h : ∀ i, θ x i = D i (a x i))
    (k : Keys (gates f θ)) :
    responses f θ x k = flipBits (full f a) x (testAt D k.val.2) := by
  unfold responses failures gates shift key flipBits full
  apply congrArg Bool.not
  apply congrArg f
  ext i
  simp [h,active,testAt]

omit [DecidableEq Q] in
theorem Supplied.response_bound (hs : Supplied a θ n) (f : Finset I → Bool) :
    (bitMatrix (responses f θ)).rank ≤ n*((bitMatrix (full f a)).rank + 1) := by
  obtain ⟨D,w,he⟩ := hs
  let M := fun i => bitMatrix fun x (k : Keys (gates f θ)) =>
    flipBits (full f a) x (testAt (D i) k.val.2)
  have hm : bitMatrix (responses f θ) = Matrix.of (fun x k => M (w x) x k) := by
    ext x k
    simp only [M,Matrix.of_apply,bitMatrix_apply,supply_entry _ (he x)]
  rw [hm]
  exact combine M w fun _ => (rank_pullInputs _ id _).trans (flip_rank_le _)

theorem Supplied.clusters (hs : Supplied a θ n) (h : Changes g a (gates f θ))
    (hr : (bitMatrix (full f a)).rank ≤ r) :
    Clusters g (2^codeBits (n*(r+1)*(r+1)^2) r) :=
  h.clusters hr ((hs.response_bound f).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right hr 1)))

end LogRank.Contexts
