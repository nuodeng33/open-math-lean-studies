module

public import StructureCompetition.PencilSelection.EarlyRows

/-!
# Canonical octic and twelve above the early space

PAIR-OBSTRUCTION.md §4. Reduce the octic by the four early rows.
Then remove the reduced octic from the twelve before clearing those
four rows. This recovers the space without assuming a nonzero residue.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def clearEarly (p : ℝ[X]) :=
  p - (C (p.coeff 4)*X^4 + C (p.coeff 2)*X^2 + C (p.coeff 1)*X + C (p.coeff 0))

def cleared (p : ℝ[X]) : Prop :=
  p.coeff 4 = 0 ∧ p.coeff 2 = 0 ∧ p.coeff 1 = 0 ∧ p.coeff 0 = 0

structure ReducedBasis (H T : ℝ[X]) : Prop where
  h8 : H ∈ alignedRows 2 0
  top8 : H.coeff 8 = 1
  zero8 : cleared H
  t12 : T ∈ alignedRows 3 0
  top12 : T.coeff 12 = 1
  floor : T.coeff 8 = 0
  zero12 : cleared T

abbrev basisSpace (H T : ℝ[X]) := augment (augment early H) T

variable {p q H T : ℝ[X]} {V : Reg} {k : ℕ}

theorem clearEarly_mem (p : ℝ[X]) : p-clearEarly p ∈ early := by
  rw [clearEarly,sub_sub_cancel]
  have h : C (p.coeff 0) ∈ early := by simpa using mul_C_mem (p.coeff 0) early_one
  exact early.add_mem (early.add_mem (early.add_mem (mul_C_mem _ early_X4)
    (mul_C_mem _ early_X2)) (mul_C_mem _ early_X)) h

theorem clearEarly_cleared (p : ℝ[X]) : cleared (clearEarly p) := by
  simp only [cleared,clearEarly,coeff_sub,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]
  norm_num

theorem clearEarly_coeff (p : ℝ[X]) {n : ℕ} (hn : 4 < n) :
    (clearEarly p).coeff n = p.coeff n := by
  have h := program_degree program_early _ (clearEarly_mem p)
  have hz := coeff_eq_zero_of_natDegree_lt (h.trans_lt hn)
  exact (sub_eq_zero.mp ((coeff_sub ..).symm.trans hz)).symm

theorem clearEarly_aligned (h : p ∈ alignedRows k 0) (hk : 2 ≤ k) :
    clearEarly p ∈ alignedRows k 0 := by
  have he := aligned_lower (k := k) (τ := 0) (program_degree program_early)
    (show 2^2 < 4*k-1 by omega)
  simpa only [sub_sub_cancel] using (alignedRows k 0).sub_mem h (he (clearEarly_mem p))

theorem reduce_basis (hp : p ∈ alignedRows 2 0) (hp' : p.coeff 8 = 1)
    (hq : q ∈ alignedRows 3 0) (hq' : q.coeff 12 = 1) :
    ∃ H T, ReducedBasis H T ∧ basisSpace p q = basisSpace H T := by
  let H := clearEarly p
  let u := q-C (q.coeff 8)*H
  have h₈ : H ∈ alignedRows 2 0 := clearEarly_aligned hp le_rfl
  have ht : H.coeff 8 = 1 := (clearEarly_coeff p (by decide : 4 < 8)).trans hp'
  have hu : u ∈ alignedRows 3 0 := (alignedRows 3 0).sub_mem hq
    (mul_C_mem _ (aligned_mono (i := 2) (j := 3) (by decide) h₈))
  have hz : H.coeff 12 = 0 := coeff_eq_zero_of_natDegree_lt
    ((aligned_bound 2 0 H h₈).trans_lt (by decide))
  refine ⟨H,clearEarly u,⟨h₈,ht,clearEarly_cleared _,clearEarly_aligned hu (by decide),
    ?_,?_,clearEarly_cleared _⟩,?_⟩
  · rw [clearEarly_coeff _ (by decide : 4 < 12)]
    dsimp only [u]
    rw [coeff_sub,coeff_C_mul,hq',hz,mul_zero,sub_zero]
  · rw [clearEarly_coeff _ (by decide : 4 < 8)]
    dsimp only [u]
    rw [coeff_sub,coeff_C_mul,ht,mul_one,sub_self]
  have ha : q-clearEarly u ∈ augment early H := by
    convert (augment early H).add_mem (mul_C_mem (q.coeff 8) (new_mem early H))
      (old_mem (clearEarly_mem u)) using 1
    dsimp only [u]
    ring
  rw [basisSpace,basisSpace,augment_eq (clearEarly_mem p)]
  exact augment_eq ha

end
end StructureCompetition.PencilSelection
