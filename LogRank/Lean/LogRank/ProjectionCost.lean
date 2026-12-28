module

public import LogRank.ProjectionTable

/-! A short interactive protocol. First send the address, next
send the symbol at that address, finally send the answer. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Literals

open Finset Profile
variable {X Y : Type} {f : X → Y → Bool} {b : Bool}
  {m n d k r h : ℕ}

variable {U : X → Fin m → Bool} {V : Y → Fin m → Bool}
  {T S : Finset Y} {a : Y → Bool} {t : ℕ}

variable {q l : ℕ}

open LogRankConjecture

theorem table_rank [Fintype Y] (z : ArrayOf Y l q) :
    (bitMatrix (table z)).rank ≤ l*q := by
  let A : Matrix (Row l q) (Fin l × Fin q) ℝ := Matrix.of fun x j =>
    if x.1 = j.1 then bit (x.2 j.2) else 0
  let B : Matrix (Fin l × Fin q) Y ℝ := Matrix.of fun j y =>
    if j.2 = z j.1 y then 1 else 0
  have he : bitMatrix (table z) = A * B := by
    ext x y
    rw [Matrix.mul_apply,Fintype.sum_prod_type]
    simp [A,B,bit,table]
    split <;> simp_all
  rw [he]
  exact (Matrix.rank_mul_le_left _ _).trans (A.rank_le_card_width.trans (by simp))

theorem cheap [NeZero l] [NeZero q] (z : ArrayOf Y l q) :
    Computes (table z) (height l + (height q + 1)) := by
  have ha : Fintype.card (Fin l) ≤ 2^height l := by simpa using (lt_two_height l).le
  have hb : Fintype.card (Fin q) ≤ 2^height q := by simpa using (lt_two_height q).le
  choose L hl he using fun i => sendRight hb (z i) (fun j =>
    Protocol.sendLeft (fun x : Row l q => x.2 j) Protocol.leaf) (d := 1) (fun _ => le_rfl)
  obtain ⟨P,hp,hr⟩ := sendLeft ha Prod.fst L hl
  refine ⟨P,funext fun x => funext fun y => ?_,hp⟩
  rw [hr,he]
  rfl

def cost (t : ℕ) := height (count t) + (height (rangeSize t) + 1)

theorem examples (t : ℕ) [NeZero t] :
    ∃ f : Row (count t) (rangeSize t) → Fin (2^t) → Bool,
      Full f t ∧ (bitMatrix f).rank ≤ count t * rangeSize t ∧ Computes f (cost t) := by
  have ht := NeZero.pos t
  let _ : NeZero (count t) := ⟨by unfold count;omega⟩
  let _ : NeZero (rangeSize t) := ⟨by unfold rangeSize;positivity⟩
  obtain ⟨z,hz⟩ := exists_family t
  exact ⟨_,hz.full,table_rank z,cheap z⟩

end LogRank.Literals
