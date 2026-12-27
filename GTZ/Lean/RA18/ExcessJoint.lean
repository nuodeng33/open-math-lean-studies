module

public import RA18.ExcessAlignment
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! Reciprocity forces equal support sizes whenever two contacts detect a common label. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Excess
open Matrix Finset Filter Topology Universal
open scoped Classical
variable {ι : Type} [Fintype ι] {r : ℕ}
    {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ}


variable {T : Finset (Finset ι)}

namespace Chart
variable (P : Chart T A w)

def supportSet (J : T) := univ.filter fun i => P.F J i ≠ 0

theorem mem_support (J : T) (i : ι) : i ∈ P.supportSet J ↔ P.F J i ≠ 0 := by
  simp [supportSet]

theorem sum_support (he : P.Aligned) {J : T} {i : ι} (hi : P.F J i ≠ 0)
    (S : T) :
    ∑ k, P.B S k * P.F J k = (P.supportSet J).card * (P.B S i * P.F J i) := by
  have hs : ∑ k, P.B S k * P.F J k =
      ∑ k ∈ P.supportSet J, P.B S k * P.F J k :=
    (sum_subset (subset_univ _) fun k _ h => by
      have hw : P.F J k = 0 := not_not.mp (mt (P.mem_support J k).mpr h)
      simp [hw]).symm
  rw [hs,sum_congr rfl (g := fun _ => P.B S i * P.F J i)
    (fun k hk => he J k i ((P.mem_support J k).mp hk) hi S),sum_const,nsmul_eq_mul]

theorem reciprocal (J S : T) :
    ∑ k, P.B S k * P.F J k = ∑ k, P.B J k * P.F S k := by
  have hh (U V : T) :
      (∑ k, P.B U k * P.F V k) = (∑ k, P.B U k * P.B V k) +
        ∑ k, P.B U k * P.C V k := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    change _ = P.B U k * (P.F V k - P.C V k) + _
    ring
  rw [hh S J,hh J S,P.bc,P.bc]
  exact congrArg (· + 0) (sum_congr rfl fun k _ => mul_comm _ _)

theorem equal_card (hm : Few T A w) (he : P.Aligned) {J S : T} {i : ι}
    (hi : i ∈ P.supportSet J) (hs : i ∈ P.supportSet S) :
    (P.supportSet J).card = (P.supportSet S).card := by
  have hj := (P.mem_support J i).mp hi
  have hk := (P.mem_support S i).mp hs
  have h := P.reciprocal J S
  rw [P.sum_support he hj S,P.sum_support he hk J,P.bon S i hk,P.bon J i hj,
    mul_right_comm (1-w i) (P.F S i)] at h
  have ht := sub_pos.mpr (hm.budget.lt i)
  have hv := mul_right_cancel₀ (mul_ne_zero (mul_ne_zero ht.ne' hj) hk) h
  exact_mod_cast hv

end Chart

end RA18.Weight.Excess
