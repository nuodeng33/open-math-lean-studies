module

public import LogRank.BrookEmitDiff
public import LogRank.BrookWick

/-! Normal ordering for one letter separates the direct term from the crossed current. -/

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

theorem raiseOne_adjoint {X : I → FieldOf I} {q : FieldOf I}
    (hx : ∀ i, Within k (X i)) (hq : Within m q) (hk : k+1 ≤ d) (hm : m ≤ d) :
    bracket d (raiseOne X) q = ∑ i, bracket d (X i) (part i q) := by
  rw [raiseOne,bracket_sum_left]
  exact sum_congr rfl fun i _ => creation_adjoint i (hx i) hq hk hm

theorem sqMean_raiseOne {X : I → FieldOf I} (hx : ∀ i, Within k (X i)) (hk : k+1 ≤ d) :
    sqMean d (raiseOne X) = vsq d X +
      ∑ i, ∑ j, bracket d (part j (X i)) (part i (X j)) := by
  rw [← bracket_self,raiseOne_adjoint hx (within_raiseOne hx) hk hk,vsq,
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [part_raiseOne i hx,bracket_add_right,bracket_self,raiseOne,bracket_sum_right]
  congr 1
  exact sum_congr rfl fun j _ =>
    (part_adjoint j (hx i) ((hx j).part i) (by omega) (by omega)).symm

theorem emitOne_eq {T : Matrix I (V × I) ℝ} {q : FieldOf I}
    (hq : Within k q) (hk : k-1+1 ≤ d) :
    (∑ v, sqMean d (emitOne T q v)) =
      (∑ j, ∑ v, sqMean d (stream T j q v)) + current d T (fun i => part i q) := by
  have h (v : V) := sqMean_raiseOne (fun j => within_stream T hq j v) hk
  simp only [emitOne,h,part_stream T hq,sum_add_distrib,vsq,current]
  congr 1
  · exact sum_comm
  rw [sum_comm (s := univ) (t := @univ I _),sum_comm (s := @univ I _) (t := @univ I _)]
  exact sum_congr rfl fun i _ => sum_comm

end LogRank.Square.Fast.Brook
