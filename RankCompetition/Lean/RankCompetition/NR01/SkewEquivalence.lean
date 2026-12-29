module

public import RankCompetition.NR01.SkewPacking
public import RankCompetition.NR01.SkewCayley
public import RankCompetition.NR01.SharedThreshold

/-!
The packing obstruction at the preceding width is equivalent to NR-01. Through the connected-strategy characterization, it yields a uniform intrinsic gap.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Real
open RankCompetition.NR01.Odd.Gon
open scoped Classical
namespace RankCompetition.NR01.Skew

variable {r n j : ℕ}

/-- The same equation handles all vertices and all facets. -/
theorem factors_iff (hn : 3 ≤ n) :
    Factors (slack n) r ↔ ∃ D : System (tan (theta n)) r, D.Many n := by
  refine ⟨fun hf => ?_,?_⟩
  · obtain ⟨D,hD⟩ := of_factors hn hf
    exact ⟨D,root,root_inj n,hD⟩
  · rintro ⟨D,hD⟩
    exact recover hn hD

def Misses (n r : ℕ) : Prop :=
  ∀ D : System (tan (theta n)) r, ¬ D.Many n

theorem misses_iff (hn : 3 ≤ n) : Misses n r ↔ ¬ Factors (slack n) r := by
  rw [factors_iff hn]
  exact not_exists.symm

theorem exact_iff (hn : 3 ≤ n) :
    Exact n (prediction n) ↔ Misses n (prediction n - 1) := by
  have hk : 2 ≤ Nat.clog 2 n := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr
    (by norm_num;omega)
  have hm : 0 < prediction n := by unfold prediction; dsimp; split <;> omega
  rw [misses_iff hn]
  constructor
  · exact fun h hf => (Nat.not_le.mpr (by omega : prediction n-1 < prediction n)) (h.2 hf)
  · refine fun h => ⟨upper n hn,?_⟩
    intro s hs
    by_contra! he
    exact h (Factors.pad hs (by omega))

theorem original_iff :
    Target ↔ ∀ n : ℕ, 3 ≤ n → Misses n (prediction n - 1) :=
  forall_congr' fun _ => forall_congr' fun hn => exact_iff hn

theorem separation (hn : 3 ≤ n) (hj : 1 ≤ j) :
    Shared.Separated n j (prediction n-1) ↔ Misses n (prediction n-1) :=
  (Shared.connected_iff hn hj).trans (exact_iff hn)

theorem stable (hn : 3 ≤ n) (h : Misses n (prediction n-1)) :
    Shared.Uniform n (prediction n-1) :=
  Shared.uniform_of_separated hn le_rfl ((separation hn le_rfl).mpr h)

end RankCompetition.NR01.Skew
