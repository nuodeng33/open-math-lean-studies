import MAISO4FirstCap
import MAISO4Slice

/-! # A row in the actual tied network, and recovery of coefficients
No new normalization or proxy loss: summing these rows is definitionally the
same tiedRisk used in the first-cap theorem. -/
open MeasureTheory Set
open scoped BigOperators Classical Topology
namespace MAIS.O4.Rank
noncomputable section

open SparseUniform O4FirstCap
variable {n m : ℕ} {S c : ℝ}

abbrev Net (n m : ℕ) := Matrix (Fin n) (Fin m) ℝ


def affineRow (g : X m) (d : ℝ) (x : X m) : ℝ :=
  d + ∑ k, g k * x k

def err (g : X m) (d : ℝ) (j : Fin m) (x : X m) : ℝ :=
  (x j - relu (affineRow g d x)) ^ 2

def row (S : ℝ) (W : Net n m) (b : X m) (j : Fin m) : ℝ :=
  ∫ x, err ((W.transpose * W) j) (b j) j x ∂inputLaw m S

theorem tied_total (W : Net n m) (b : X m) :
    tiedRisk S W b = ∑ i, row S W b i := rfl

theorem row_nonneg (W : Net n m) (b : X m) (j : Fin m) :
    0 ≤ row S W b j := integral_nonneg fun _ => sq_nonneg _

theorem err_cont (g : X m) (d : ℝ) (j : Fin m) :
    Continuous (err g d j) := by
  unfold err affineRow relu
  fun_prop

theorem split_affine (g : X m) (d : ℝ) (x : X m) (i : Fin m) :
    affineRow g d x =
      d + g i * x i + ∑ k ∈ Finset.univ.erase i, g k * x k := by
  unfold affineRow
  rw [←Finset.add_sum_erase Finset.univ (fun k => g k * x k) (Finset.mem_univ i)]
  ring

theorem freeze_affine (g : X m) (d : ℝ) (x : X m) (i : Fin m) (t : ℝ) :
    affineRow g d (Function.update x i t) =
      d + g i * t + ∑ k ∈ Finset.univ.erase i, g k * x k := by
  rw [split_affine _ _ _ i, Function.update_self]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]

theorem coefficient_recovery (g : X m) (d : ℝ) (j : Fin m)
    (h : ∀ x ∈ inside m, err g d j x = 0) :
    d = 0 ∧ ∀ k, g k = if k = j then 1 else 0 := by
  have ha (x : X m) (hx : x ∈ inside m) : affineRow g d x = x j := by
    have he : x j = max 0 (affineRow g d x) :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp (h x hx))
    have hp : 0 < x j := (hx j trivial).1
    rcases le_total 0 (affineRow g d x) with h' | h'
    · exact ((max_eq_right h').symm.trans he.symm)
    · rw [max_eq_left h'] at he
      exact (hp.ne he.symm).elim
  let z : X m := fun _ => 1 / 2
  have hz : z ∈ inside m := fun _ _ => by norm_num [z]
  have hk (k : Fin m) : g k = if k = j then 1 else 0 := by
    have hc : Function.update z k (3/4) ∈ inside m := by
      intro l _
      by_cases hl : l = k
      · subst l; rw [Function.update_self]; norm_num
      · rw [Function.update_of_ne hl]; exact hz l trivial
    have h₁ := ha z hz
    have h₂ := ha _ hc
    rw [split_affine _ _ _ k] at h₁
    rw [freeze_affine] at h₂
    by_cases he : k = j
    · subst k
      rw [Function.update_self] at h₂
      rw [if_pos rfl]
      change d + g j * (1 / 2) + _ = 1 / 2 at h₁
      linarith
    · rw [Function.update_of_ne (Ne.symm he)] at h₂
      rw [if_neg he]
      change d + g k * (1 / 2) + _ = z j at h₁
      linarith
  refine ⟨?_, hk⟩
  have h₀ := ha z hz
  simp [affineRow,hk] at h₀
  exact h₀

theorem row_zero_iff (hS : 0 ≤ S) (hu : S < 1) (W : Net n m) (b : X m) (j : Fin m) :
    row S W b j = 0 ↔
      b j = 0 ∧ ∀ k, (W.transpose * W) j k = if k = j then 1 else 0 := by
  constructor
  · intro hr
    exact coefficient_recovery _ _ _ (vanishing hS hu (err_cont _ _ _) (fun _ => sq_nonneg _) hr)
  · rintro ⟨hb,hg⟩
    unfold row
    refine (integral_congr_ae ?_).trans (integral_zero (X m) ℝ)
    filter_upwards [inputLaw_ae_unit m hS hu.le] with x hx
    have hxj : 0 ≤ x j := hx.1 j
    simp [err,affineRow,hb,hg,relu,max_eq_right hxj]

#print axioms row_zero_iff

end
end MAIS.O4.Rank
