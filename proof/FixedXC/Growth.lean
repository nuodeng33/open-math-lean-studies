module

public import FixedXC.Lift
public import FixedXC.RankReduction
public import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.Order.Lattice.Nat

/-! Worst-case functions. We verify attainment and the usual little-o statements. -/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace FixedXC

open PolygonXC Asymptotics Filter
variable {d n r : ℕ}

private theorem full_width {J : Type} (M : Fin n → J → ℝ) (h : ∀ i j, 0 ≤ M i j) :
    Width M n := by
  refine ⟨fun i k ↦ if i = k then 1 else 0, fun i k ↦ ?_,
    fun j ↦ ⟨fun i ↦ M i j, fun i ↦ h i j, fun i ↦ by simp [ite_mul]⟩⟩
  by_cases hik : i = k <;> simp [hik]

theorem hull_formulation (hn : 0 < n) (p : Fin n → Point d) :
    HasExtendedFormulation (convexHull ℝ (Set.range p)) n :=
  formulation_of_test_width hn p (full_width _ (fun i j ↦ j.property i))

theorem minimal_formulation (hn : 0 < n) (p : Fin n → Point d) :
    HasExtendedFormulation (convexHull ℝ (Set.range p))
      (extensionComplexity (convexHull ℝ (Set.range p))) :=
  Nat.sInf_mem (s := {m | HasExtendedFormulation (convexHull ℝ (Set.range p)) m})
    ⟨n, hull_formulation hn p⟩

/-- The polytope has at most `n` vertices. Repetitions are allowed. -/
def worst (d n : ℕ) : ℕ :=
  sSup (Set.range fun p : Fin n → Point d ↦ extensionComplexity (convexHull ℝ (Set.range p)))

theorem worst_attained (d : ℕ) (hn : 0 < n) :
    ∃ p : Fin n → Point d, extensionComplexity (convexHull ℝ (Set.range p)) = worst d n := by
  apply Nat.sSup_mem (Set.range_nonempty _)
  refine ⟨n, ?_⟩
  rintro _ ⟨p, rfl⟩
  exact extensionComplexity_le (hull_formulation hn p)

theorem hull_le_worst (hn : 0 < n) (p : Fin n → Point d) :
    extensionComplexity (convexHull ℝ (Set.range p)) ≤ worst d n := by
  apply le_csSup _ (Set.mem_range_self p)
  refine ⟨n, ?_⟩
  rintro _ ⟨q, rfl⟩
  exact extensionComplexity_le (hull_formulation hn q)

/-- Least width for a nonnegative matrix, measured with exact real entries. -/
def nonnegativeRank {J : Type} (A : Matrix (Fin n) J ℝ) : ℕ :=
  sInf {m | Width A m}

theorem nonnegativeRank_attained {J : Type} {A : Matrix (Fin n) J ℝ} (h : ∀ i j, 0 ≤ A i j) :
    Width A (nonnegativeRank A) :=
  Nat.sInf_mem (s := {m | Width A m}) ⟨n, full_width A h⟩

theorem nonnegativeRank_le {J : Type} {A : Matrix (Fin n) J ℝ} {m : ℕ} (h : Width A m) :
    nonnegativeRank A ≤ m :=
  Nat.sInf_le (s := {m | Width A m}) h

def rankCosts (r n : ℕ) : Set ℕ :=
  {v | ∃ (l : ℕ) (A : Matrix (Fin n) (Fin l) ℝ),
    (∀ i j, 0 ≤ A i j) ∧ A.rank ≤ r ∧ nonnegativeRank A = v}

/-- All finite column counts compete in this single maximum. -/
def worstRank (r n : ℕ) := sSup (rankCosts r n)

theorem rankCosts_bdd (r n : ℕ) : BddAbove (rankCosts r n) := by
  refine ⟨n, ?_⟩
  rintro _ ⟨l, A, h, _, rfl⟩
  exact nonnegativeRank_le (full_width A h)

theorem worstRank_attained (r n : ℕ) : worstRank r n ∈ rankCosts r n := by
  apply Nat.sSup_mem _ (rankCosts_bdd r n)
  exact ⟨_, 1, 0, fun _ _ ↦ le_rfl, by simp, rfl⟩

theorem nonnegativeRank_le_worstRank {l : ℕ} {A : Matrix (Fin n) (Fin l) ℝ}
    (h : ∀ i j, 0 ≤ A i j) (hr : A.rank ≤ r) :
    nonnegativeRank A ≤ worstRank r n :=
  le_csSup (rankCosts_bdd r n) ⟨l, A, h, hr, rfl⟩

private theorem uniform_littleO {w : ℕ → ℕ}
    (h : ∀ s : ℕ, ∃ N : ℕ, ∀ n, N ≤ n → s * w n ≤ n) :
    (fun n ↦ (w n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ)) := by
  apply isLittleO_iff_nat_mul_le.mpr
  intro s
  obtain ⟨N, hN⟩ := h s
  filter_upwards [eventually_ge_atTop N] with n hn
  simp only [Real.norm_eq_abs, Nat.abs_cast]
  exact_mod_cast hN n hn

theorem Economy.worst_littleO (h : Economy (d+1)) :
    (fun n ↦ (worst d n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ)) := by
  apply uniform_littleO
  intro s
  obtain ⟨N, hN⟩ := h.extensionComplexity_bound s
  refine ⟨N+1, fun n hn ↦ ?_⟩
  obtain ⟨p, hp⟩ := worst_attained d (show 0 < n by omega)
  rw [← hp]
  exact hN n (by omega) p

theorem Economy.worstRank_littleO (h : Economy r) :
    (fun n ↦ (worstRank r n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ)) := by
  apply uniform_littleO
  intro s
  obtain ⟨N, hN⟩ := h.matrix s
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨l, A, hnn, hr, he⟩ := worstRank_attained r n
  obtain ⟨m, hm, hw⟩ := hN n hn (Fin l) A hnn hr
  rw [← he]
  exact (Nat.mul_le_mul_left s (nonnegativeRank_le (A := A) hw)).trans hm

end FixedXC
