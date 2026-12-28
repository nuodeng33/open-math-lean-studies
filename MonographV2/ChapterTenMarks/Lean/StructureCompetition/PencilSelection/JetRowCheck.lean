module

public import StructureCompetition.PencilSelection.JetLinear

/-!
# From integer inequalities to row errors in the real box

ONE-DIRECTION.md §1. The central correction has magnitude at most
2^-160. Each entry of the linear error has magnitude at most 1/512.
The nonlinear difference bound adds at most 2^-10 in operator norm.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def identityEntry (i j : Fin 43) : ℝ := if j=i then 1 else 0

structure CheckedJet (u : DyadicJet) (i : Fin 43) : Prop where
  small : |u.value| ≤ 1/2^160
  curve : u.curve ≤ 2^90
  row : ∀ j, |u.entry j-identityEntry i j| ≤ 1/512

variable {u : DyadicJet} {i j : Fin 43}

theorem dyadic_bound {a : ℤ} {k m : ℕ} (hm : 0 < m)
    (h : a.natAbs*m ≤ (jetScale k).natAbs) :
    |(a:ℝ)/(jetScale k : ℝ)| ≤ 1/(m:ℝ) := by
  have hc : (a.natAbs:ℝ)*m ≤ ((jetScale k).natAbs:ℝ) := by exact_mod_cast h
  rw [Nat.cast_natAbs,Int.cast_abs,Nat.cast_natAbs,Int.cast_abs,abs_of_pos (jetScale_pos _)] at hc
  rw [abs_div,abs_of_pos (jetScale_pos _),div_le_div_iff₀ (jetScale_pos _) (by positivity),one_mul]
  exact hc

theorem entry_checked (h : slopeCheck u i.val j.val = true) :
    |u.entry j-identityEntry i j| ≤ 1/512 := by
  have he := dyadic_bound (a := u.row j.val - if j.val=i.val then jetScale u.weight else 0)
    (k := u.weight) (m := 512) (by decide) (of_decide_eq_true h)
  by_cases ht : j=i
  · subst j
    simpa only [identityEntry,ite_true,DyadicJet.entry,Int.cast_sub,sub_div,
      div_self (jetScale_pos _).ne',Nat.cast_ofNat] using he
  have hh : j.val ≠ i.val := fun e => ht (Fin.ext e)
  simpa only [identityEntry,ite_eq_right ht,ite_eq_right hh,sub_zero,
    DyadicJet.entry,Nat.cast_ofNat] using he

theorem jet_checked (h : checkJet u i.val = true) : CheckedJet u i := by
  simp only [checkJet,Bool.and_eq_true,decide_eq_true_eq,checkCount_spec] at h
  refine ⟨?_,h.1.2,fun j => entry_checked (h.2 _ j.isLt)⟩
  simpa only [DyadicJet.value,Nat.cast_pow,Nat.cast_ofNat] using
    dyadic_bound (by positivity) h.1.1

theorem CheckedJet.difference (h : CheckedJet u i) (x : SeedVector) :
    |u.evaluate x-x i| ≤ 43*((1/512)*‖x‖) := by
  have he : ∑ j, identityEntry i j*x j = x i := by simp [identityEntry]
  rw [DyadicJet.evaluate,← he,← Finset.sum_sub_distrib]
  apply jet_sum_bound
  intro j
  rw [← sub_mul]
  exact abs_product_bound (h.row j) (by rw [← Real.norm_eq_abs];exact norm_le_pi_norm x j)

theorem CheckedJet.error (h : CheckedJet u i) {p : SeedVector} {f : SeedVector → ℝ}
    (hf : JetModels p u f) {x y : SeedVector} (hx : x ∈ jetBox p) (hy : y ∈ jetBox p) :
    |f x-f y-(x-y) i| ≤ (1/4)*‖x-y‖ := by
  have he := add_le_add (hf.curve _ hx _ hy) (h.difference (x-y))
  have ht := (abs_add_le _ _).trans he
  rw [sub_add_sub_cancel] at ht
  have hu : (u.curve:ℝ) ≤ 2^90 := by exact_mod_cast h.curve
  have hs := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu jetRadius_pos.le)
    (norm_nonneg (x-y))
  unfold jetRadius at hs ht
  linarith only [hs,ht,norm_nonneg (x-y)]

end
end StructureCompetition.PencilSelection
