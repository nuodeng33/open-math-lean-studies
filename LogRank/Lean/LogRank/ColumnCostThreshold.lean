module

public import LogRank.ColumnCostRelative

/-! A single short block bound yields a deterministic protocol on the given table. Restrictions may use entirely different representations. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ColumnCost

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BinaryGrowth StatePick
variable {ε : ℝ} [Fintype X] [Fintype Y] [Fintype Z]

variable {f : X → Y → Bool} {a p j u : ℕ}

open Abundant

def Affordable (f : X → Y → Bool) (u : ℕ) : Prop :=
  Portfolio f u u (u+1)

theorem pay (hu : 8 ≤ u) :
    spend u u (u+1) (u+3) ≤ 8*(256*u^3) := by
  have hh : height u ≤ u+1 := Nat.succ_le_succ (Nat.log_le_self _ _)
  have hw : width u u (u+1) (u+3)+1 ≤ 7*u := by unfold width; omega
  have hv : 1+(u+3+1) ≤ 2*u := by omega
  have hj : u ≤ u^3 := by
    simpa using Nat.pow_le_pow_right (show 0 < u by omega) (show 1 ≤ 3 by decide)
  unfold spend
  apply le_trans (b := u+1+128*(2*u)*u*(7*u))
  · gcongr
  linarith only [hj,hu]

theorem Affordable.pays (h : Affordable f u) (hu : 8 ≤ u) (hr : height r ≤ u) :
    Small f (8*(256*u^3)) (2*(r+1)) := by
  refine ⟨u,u,u+1,u+3,by omega,le_rfl,?_,pay hu,h⟩
  rw [pow_succ']
  exact Nat.mul_le_mul_left _ ((lt_two_height r).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem run (hr : (commMatrix f).rank ≤ r) (hu : 8 ≤ u) (hh : height r ≤ u)
    (h : ∀ {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
      (l : I ↪ X) (e : J ↪ Y), let g := fun i j => f (l i) (e j)
      Affordable g u ∨ Affordable (Function.swap g) u) :
    detCommComplexity f ≤ 8192*u^4 := by
  apply (protocol hr (Nat.succ_pos r) (j := 0) (p := 256*u^3) (by simp; omega)
    (fun l e => (h l e).imp (fun ht => ht.pays hu hh) (fun ht => ht.pays hu hh))).trans
  have hj : u ≤ u^3 := by
    simpa using Nat.pow_le_pow_right (show 0 < u by omega) (show 1 ≤ 3 by decide)
  have hv : u^3 ≤ u^4 := Nat.pow_le_pow_right (by omega) (by decide)
  unfold Cascade.price
  apply le_trans (b := 2*u*(2050*u^3)+0+3)
  · simp only [pow_zero,tsub_self,mul_zero]
    gcongr <;> omega
  linarith only [hj,hu,hv]

end LogRank.ColumnCost
