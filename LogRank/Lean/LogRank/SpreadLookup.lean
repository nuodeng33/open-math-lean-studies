module

public import LogRank.SpreadApplications

/-! A three-message table with ordinary rank exactly the square of the address alphabet. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Spread

open Finset Real
open scoped Classical
variable {A B C D I G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype G]

open Matrix Module LogRankConjecture

variable {n : ℕ}
abbrev InputL (n : ℕ) := Fin n × (Fin n → Bool)
abbrev InputR (n : ℕ) := Fin n → Option (Fin n)

/-- Alice specifies the address, Bob points to a bit of her private word,
and the missing pointer specifies the constant zero answer. -/
def lookup (u : InputL n) (v : InputR n) : Bool := (v u.1).elim false u.2

def oneBit (n : ℕ) (ij : Fin n × Fin n) (v : InputR n) : ℝ :=
  if v ij.1 = some ij.2 then 1 else 0

theorem lookup_span (u : InputL n) :
    commMatrix lookup u ∈ Submodule.span ℝ (Set.range (oneBit n)) := by
  have he : commMatrix lookup u =
      ∑ j : Fin n, (if u.2 j then (1:ℝ) else 0) • oneBit n (u.1,j) := by
    funext v
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    cases h : v u.1 with
    | none => simp [commMatrix,lookup,h,oneBit]
    | some k => simp [commMatrix,lookup,h,oneBit]
  rw [he]
  exact Submodule.sum_mem _ (fun _ _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self _)))

theorem lookup_rank (n : ℕ) : (commMatrix (lookup (n := n))).rank = n*n := by
  apply le_antisymm
  · rw [← Matrix.finrank_span_range_row]
    have h : Submodule.span ℝ (Set.range (commMatrix (lookup (n := n))).row) ≤
        Submodule.span ℝ (Set.range (oneBit n)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a,rfl⟩
      exact lookup_span _
    exact (Submodule.finrank_mono h).trans ((finrank_range_le_card _).trans_eq (by simp))
  let l (ij : Fin n × Fin n) : InputL n := (ij.1,fun j => decide (j=ij.2))
  let r (ij : Fin n × Fin n) : InputR n := fun i => if i=ij.1 then some ij.2 else none
  have hm : (commMatrix lookup).submatrix l r = 1 := by
    ext ⟨i,j⟩ ⟨k,t⟩
    by_cases h : i=k <;> simp [commMatrix,l,r,lookup,Matrix.one_apply,h,eq_comm]
  have h := (commMatrix lookup).rank_submatrix_le l r
  simpa only [hm,Matrix.rank_one,Fintype.card_prod,Fintype.card_fin] using h

theorem lookup_cost (n : ℕ) :
    detCommComplexity (lookup (n := n)) ≤ height n + (height (n+1) + 1) := by
  apply Computes.cost_le
  rcases isEmpty_or_nonempty (Fin n) with hn|hn
  · exact ⟨.leaf false,funext fun x => isEmptyElim x.1,Nat.zero_le _⟩
  have step (i : Fin n) := sendRight
    (show Fintype.card (Option (Fin n)) ≤ 2^height (n+1) by
      simpa using (lt_two_height (n+1)).le)
    (fun v : InputR n => v i) (fun j => Protocol.sendLeft
      (fun u : InputL n => j.elim false u.2) Protocol.leaf)
    (d := 1) (fun _ => le_rfl)
  choose g hg he using step
  obtain ⟨P,hp,h⟩ := sendLeft (by simpa using (lt_two_height n).le :
    Fintype.card (Fin n) ≤ 2^height n) Prod.fst g hg
  exact ⟨P,funext fun x => funext fun y => (h x y).trans (he _ _ _),hp⟩

end LogRank.Spread
