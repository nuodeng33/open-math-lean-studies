module

public import LogRank.SquareSlotRead

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression

open scoped Classical

variable {Z I : Type} {d : ℕ}

def present (a : Key Z d) : ℝ := if a = empty Z d then 0 else 1

def clean (x : Key Z d → ℝ) : Key Z d → ℝ := fun a => present a * x a

theorem clean_nil (x : Key Z d → ℝ) : clean x (empty Z d) = 0 := by
  simp [clean,present]

theorem clean_of {x : Key Z d → ℝ} (h : x (empty Z d) = 0) : clean x = x := by
  funext a
  by_cases e : a = empty Z d
  · rw [e,clean_nil,h]
  simp [clean,present,e]

theorem clean_diff (x y : Key Z d → ℝ) : clean (x-y) = clean x - clean y := by
  funext i
  simp [clean,mul_sub]

def prune (Z : Type) (d : ℕ) : Matrix (Duo Z d) (Duo Z d) ℝ :=
  diagonal fun p => present p.1 * present p.2

variable [Fintype Z]

theorem clean_bound (x : Key Z d → ℝ) : en (clean x) ≤ en x := by
  rw [en_sum,en_sum]
  refine sum_le_sum fun a _ => ?_
  simp only [clean,present]
  split_ifs <;> simp [sq_nonneg]

theorem prune_pair (x y : Key Z d → ℝ) :
    prune Z d *ᵥ Moment.tens x y = Moment.tens (clean x) (clean y) := by
  funext p
  simp only [mulVec,dotProduct,prune,diagonal_apply,Moment.tens,clean]
  simp [ite_mul]
  ring

theorem prune_cost (Z : Type) [Fintype Z] (d : ℕ) : Cost (prune Z d) 1 := by
  intro x
  rw [one_mul,en_sum,en_sum]
  refine sum_le_sum fun a _ => ?_
  simp [mulVec,dotProduct,prune,diagonal_apply,ite_mul,present]
  split_ifs <;> simp [sq_nonneg]

/-- One output shared by two positive inputs. -/
def shared (H : Matrix (Key Z d) I ℝ) : Matrix I (Duo Z d) ℝ :=
  Hᵀ * merge Z d * prune Z d

theorem shared_entry (H : Matrix (Key Z d) I ℝ) (i : I) (a b : Key Z d) :
    shared H i (a,b) = (Hᵀ * merge Z d) i (a,b) * (present a * present b) :=
  mul_diagonal _ _ _ _

theorem shared_pair (H : Matrix (Key Z d) I ℝ) (x y : Key Z d → ℝ) :
    shared H *ᵥ Moment.tens x y = Hᵀ *ᵥ concat (clean x) (clean y) := by
  rw [shared,← mulVec_mulVec,prune_pair,← mulVec_mulVec]
  rfl

theorem merge_cost (Z : Type) [Fintype Z] (d : ℕ) : Cost (merge Z d) (d+1) :=
  merge_bound

variable [Fintype I]

theorem shared_cost {H : Matrix (Key Z d) I ℝ} (hh : Moment.Contractive H) :
    Cost (shared H) (d+1) := by
  have hb := ((cost_one hh.trans).comp (merge_cost Z d) zero_le_one).comp
      (prune_cost Z d) (by positivity)
  rw [one_mul,mul_one] at hb
  exact hb

end LogRank.Square
