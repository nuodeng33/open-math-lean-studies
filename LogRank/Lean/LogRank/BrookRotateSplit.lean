module

public import LogRank.BrookRotateSector

/-! The site matrix cannot couple two different support patterns. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {I J V : Type} [Fintype I] [Fintype J] [Fintype V] {d k n m : ℕ}
    {T : Matrix I (V × J) ℝ} {δ : ℝ}

namespace Sector
variable {A : Type} [Fintype A] [DecidableEq A] {s : Finset I}

omit [Fintype I] [Fintype J] in
private theorem active_pair (hs : RowSupport T s)
    (p : J × (A → I) → ℝ) (a : A) (j l : J) (x : A → I) (i : I) :
    Exchange.swap (system T (pattern s x) a) j l (x a) i *
      restrict s (pattern s x) p (l,Function.update x a i) =
    Exchange.swap (Exchange.slices T) j l (x a) i * p (l,Function.update x a i) := by
  by_cases ha : x a ∈ s
  · have hw : system T (pattern s x) a = Exchange.slices T := by
      simp [system,pattern,ha]
    rw [hw]
    by_cases hi : i ∈ s
    · rw [restrict,ite_eq_left (pattern_update ha hi)]
    simp [Exchange.swap,Matrix.mul_apply,Exchange.slices,hs i hi]
  simp [system,pattern,ha,Exchange.swap,Matrix.mul_apply,Exchange.slices,Function.swap,hs _ ha]

omit [Fintype I] [Fintype J] in
private theorem restore_pair (hs : RowSupport T s)
    (p : J × (A → I) → ℝ) (a : A) (j l : J) (x : A → I) (i : I) :
    (∑ w : A → Bool, restrict s w p (j,x) *
      (Exchange.swap (system T w a) j l (x a) i *
        restrict s w p (l,Function.update x a i))) =
    p (j,x) * (Exchange.swap (Exchange.slices T) j l (x a) i *
      p (l,Function.update x a i)) := by
  rw [sum_eq_single_of_mem (pattern s x) (mem_univ _)]
  · rw [active_pair hs,restrict,ite_eq_left rfl]
  intro w _ hw
  rw [restrict,ite_eq_right (Ne.symm hw),zero_mul]

theorem crossed_split (hs : RowSupport T s) (p : J × (A → I) → ℝ) (a : A) :
    (∑ w : A → Bool, Exchange.crossed (system T w) a (restrict s w p)) =
      Exchange.crossed (fun _ => Exchange.slices T) a p := by
  simp only [crossed_expansion]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun i _ => restore_pair hs p a j l x i

end Sector

end LogRank.Square.Fast.Brook
