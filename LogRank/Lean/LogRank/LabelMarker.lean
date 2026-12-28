module

public import LogRank.LabelChange
public import LogRank.BlockLiftAux

/-! Add one equality test on a separate alphabet. On a fixed diagonal
block, this changes every diagonal bit of an arbitrary perturbation. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockLift

open Finset
variable {n m : ℕ}


abbrev Indexed (n q : ℕ) := Square n × Fin q

variable {q : ℕ}

def mark (B : Board n) (q : ℕ) (x y : Indexed n q) :=
  relation B x.1 y.1 ^^ decide (x.2 = y.2)

def noisy (B : Board n) (g : Indexed n q → Indexed n q → Bool) := changeBy (mark B q) g

theorem test_cost (n q : ℕ) :
    (bitMatrix (fun x y : Indexed n q => decide (x.2=y.2))).rank ≤ q := by
  let f (i j : Fin q) := decide (i=j)
  exact (rank_pullInputs f (fun x : Indexed n q => x.2) Prod.snd).trans
    ((Matrix.rank_le_card_width _).trans (Fintype.card_fin q).le)

theorem mark_rank (B : Board n) (q : ℕ) : (bitMatrix (mark B q)).rank + 1 ≤
    2*(2^(2052*n)+1)*(q+1) :=
  change_cap ((rank_pullInputs (relation B) (fun x : Indexed n q => x.1) Prod.fst).trans
    (rank_ceiling B)) (test_cost n q)

theorem diagonal_rank (f : Fin q → Fin q → Bool) :
    q ≤ (bitMatrix (fun i j => decide (i=j) ^^ f i j)).rank + (bitMatrix f).rank := by
  classical
  let d (i : Fin q) : ℝ := if f i i then -1 else 1
  have hn (i : Fin q) : d i ≠ 0 := by unfold d; split <;> norm_num
  have he : bitMatrix (fun i j => decide (i=j) ^^ f i j) - bitMatrix f =
      Matrix.diagonal d := by
    ext i j
    by_cases h : i = j
    · subst j
      cases hf : f i i <;> norm_num [hf,d]
    cases hf : f i j <;> simp [h,hf]
  have hl := rank_sub (bitMatrix (fun i j => decide (i=j) ^^ f i j)) (bitMatrix f)
  rw [he,Matrix.rank_diagonal] at hl
  apply le_trans _ hl
  refine (Fintype.card_fin q).symm.le.trans ?_
  exact Fintype.card_le_of_injective
    (fun i : Fin q => (⟨i,hn i⟩ : {i // d i ≠ 0}))
    (fun _ _ h => congrArg Subtype.val h)

def fiber (x : Square n) (i : Fin q) : Indexed n q := (x,i)

theorem visible (B : Board n) (hn : 0 < n) (g : Indexed n q → Indexed n q → Bool)
    (x : Square n) :
    q ≤ (bitMatrix (fun i j => noisy B g (fiber x i) (fiber x j))).rank +
      (bitMatrix g).rank := by
  have he (i j : Fin q) : noisy B g (fiber x i) (fiber x j) =
      (decide (i=j) ^^ g (fiber x i) (fiber x j)) := by
    simp [noisy,changeBy,mark,fiber,relation_diag B hn]
    rfl
  simp only [he]
  exact (diagonal_rank (fun i j => g (fiber x i) (fiber x j))).trans
    (Nat.add_le_add le_rfl (rank_pullInputs g (fiber x) (fiber x)))

end LogRank.BlockLift
