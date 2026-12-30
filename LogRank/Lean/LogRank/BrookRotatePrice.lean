module

public import LogRank.BrookRotateSplit

/-! Only the occupied output sites pay the rotated factor. -/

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

def mass (s : Finset I) (p : J × (A → I) → ℝ) (a : A) :=
  ∑ z, if z.2 a ∈ s then p z ^ 2 else 0

theorem weighted_energy (s : Finset I) (p : J × (A → I) → ℝ) (g : (A → Bool) → ℝ) :
    (∑ w : A → Bool, g w * en (restrict s w p)) =
      ∑ z, g (pattern s z.2) * p z ^ 2 := by
  simp only [en_sum,Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_eq_single_of_mem (pattern s z.2) (mem_univ _)]
  · rw [restrict,ite_eq_left rfl]
  intro w _ hw
  rw [restrict,ite_eq_right (Ne.symm hw),sq,zero_mul,mul_zero]

theorem total_price (s : Finset I) (p : J × (A → I) → ℝ) (δ : ℝ) :
    (∑ w : A → Bool, (1 + ∑ a, price δ w a) * en (restrict s w p)) =
      en p + δ * ∑ a, mass s p a := by
  rw [weighted_energy]
  simp only [add_mul,one_mul,sum_add_distrib,Finset.sum_mul]
  rw [en_sum p]
  congr 1
  rw [sum_comm,Finset.mul_sum]
  exact sum_congr rfl fun a _ => by simp [mass,price,pattern,Finset.mul_sum,mul_ite,ite_mul]

theorem local_support (ht : Cost T 1) (hr : Cost (Exchange.turn T) (δ^2))
    (hδ : 0 ≤ δ) (hs : RowSupport T s) (p : J × (A → I) → ℝ) :
    (∑ a : A, Exchange.crossed (fun _ => Exchange.slices T) a p) ≤
      en p + δ * ∑ a, mass s p a := by
  have h (w : A → Bool) := (le_abs_self _).trans
    (Exchange.local_bound (system_bounds ht hr hδ w) (restrict s w p))
  have hsum := sum_le_sum (s := univ) fun w _ => h w
  rw [sum_comm,total_price] at hsum
  simpa only [crossed_split hs] using hsum

end Sector

end LogRank.Square.Fast.Brook
