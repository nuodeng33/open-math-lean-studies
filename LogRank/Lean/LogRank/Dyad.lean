module

public import LogRank.DyadAtom

/-! A uniform bound on the mass of any repeated sum in a finite binary
group. The hypothesis may be tested with an arbitrary translated subgroup
and any nonnegative logarithmic cost. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Dyad

open Finset Real Spread
open scoped Classical

variable {G : Type} [Fintype G] [AddCommGroup G]

theorem sum_atom_with (ht : Binary G) (p : Law G) (m : ℕ) (K D C : ℝ)
    (hC : 3089 ≤ C) (hK : C-1 ≤ K)
    (h : ∀ (U : AddSubgroup G) (a : G) (c : ℝ), 0 ≤ c →
      (∑ x, if x-a ∈ U then p.val x else 0) ≥ Real.exp (-c) →
      D ≤ K*Real.log (Nat.card U)+m*c) (a : G) :
    (∑ z : Fin m → G, if ∑ i, z i = a then ∏ i, p.val (z i) else 0) ≤
      Real.exp (-D/(K+C)) :=
  independent_atom ht (fun _ : Fin m => p) K D C hC hK (repeated_cost p m K D h) a

theorem sum_atom (ht : Binary G) (p : Law G) (m : ℕ) (K D : ℝ) (hK : 8192 ≤ K)
    (h : ∀ (U : AddSubgroup G) (a : G) (c : ℝ), 0 ≤ c →
      (∑ x, if x-a ∈ U then p.val x else 0) ≥ Real.exp (-c) →
      D ≤ K*Real.log (Nat.card U)+m*c) (a : G) :
    (∑ z : Fin m → G, if ∑ i, z i = a then ∏ i, p.val (z i) else 0) ≤
      Real.exp (-D/(K+8192)) :=
  sum_atom_with ht p m K D 8192 (by norm_num) (by linarith only [hK]) h a

end LogRank.Dyad
