module

public import LogRank.ShiftCost

/-! Multilinear examples pin down the power in row counting. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Translates

open Finset Matrix Module LogRankConjecture
open scoped Classical
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I] {k h d : ℕ}


open MvPolynomial
variable {n : ℕ}

abbrev Blocks (d n : ℕ) := (Fin d → Fin n) → Bool
abbrev Vars (d n : ℕ) := Fin d × Fin n

def tensor (x : Blocks d n) : MvPolynomial (Vars d n) (ZMod 2) :=
  ∑ a, C (value (x a)) * ∏ j, MvPolynomial.X (j,a j)

theorem degree_tensor (x : Blocks d n) : (tensor x).totalDegree ≤ d := by
  apply totalDegree_finsetSum_le
  intro a _
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  exact (totalDegree_finsetProd _ _).trans (by simp)

def exampleTable (x : Blocks d n) (z : Vars d n → ZMod 2) :=
  decide (MvPolynomial.eval z (tensor x) = 1)

theorem read_table (x : Blocks d n) (z : Vars d n → ZMod 2) :
    value (exampleTable x z) = MvPolynomial.eval z (tensor x) :=
  (show ∀ v : ZMod 2, value (decide (v = 1)) = v by decide) _

theorem poly_table (d n : ℕ) :
    PolynomialRows d (exampleTable (d := d) (n := n)) :=
  fun x => ⟨tensor x, degree_tensor x, fun z => (read_table x z).symm⟩

def atWord (a : Fin d → Fin n) (v : Vars d n) : ZMod 2 :=
  if a v.1 = v.2 then 1 else 0

theorem separates (x : Blocks d n) (a : Fin d → Fin n) :
    exampleTable x (atWord a) = x a := by
  apply value_injective
  rw [read_table,tensor,map_sum,sum_eq_single a]
  · simp [map_prod,atWord]
  · intro b _ hb
    obtain ⟨j,hj⟩ := Function.ne_iff.mp (Ne.symm hb)
    rw [map_mul,map_prod,prod_eq_zero (mem_univ j) (by simp [atWord,hj]),mul_zero]
  exact fun hn => False.elim (hn (mem_univ _))

theorem injective (d n : ℕ) : Function.Injective (exampleTable (d := d) (n := n)) := by
  intro x x' h
  exact funext fun a => (separates x a).symm.trans ((congrFun h (atWord a)).trans (separates x' a))

theorem exact_profiles (d n : ℕ) :
    profiles (exampleTable (d := d) (n := n)) = 2 ^ (n ^ d) := by
  rw [profiles,← Fintype.card_congr (Equiv.ofInjective _ (injective d n))]
  simp [Blocks]

theorem column_size (d n : ℕ) : Fintype.card (Vars d n → ZMod 2) = 2^(d*n) := by
  rw [Fintype.card_fun,ZMod.card,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]

theorem rank_table (d n : ℕ) :
    (commMatrix (exampleTable (d := d) (n := n))).rank ≤ 2^(d*n) :=
  (rank_le_card_width _).trans_eq (column_size d n)

end LogRank.Translates
