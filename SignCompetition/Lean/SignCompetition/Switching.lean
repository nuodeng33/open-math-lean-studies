module

public import SignCompetition.RouteSelection

/-!
The least of the three reported setup bounds really does switch.
The same three gaps can nevertheless be treated with a single
fixed robust program at a common budget and a common precision.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set SignBudget SignBudget.Concrete StructureCompetition SemiGeometry

namespace SignCompetition.Routes

def dyadic (L : ℕ) : ℝ := ((2 : ℝ)^L)⁻¹

theorem dyadic_le {j L : ℕ} : dyadic L ≤ dyadic j ↔ j ≤ L := by
  rw [dyadic, dyadic, inv_le_inv₀ (by positivity) (by positivity),
    pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)]

theorem cheb_mono : Monotone chebCost := by
  intro i j h
  have h₁ : i - 12 ≤ j - 12 := Nat.sub_le_sub_right h _
  have h₂ := Nat.clog_mono_right 2 h₁
  simp only [chebCost]
  gcongr

theorem lag_mono : Monotone lagCost := by
  intro i j h
  have hb := Nat.clog_mono_right 2 (show i + 1 ≤ j + 1 by omega)
  have h₁ : 16 * (4 * Nat.clog 2 (i+1) + 18)^2 ≤
      16 * (4 * Nat.clog 2 (j+1) + 18)^2 := by gcongr
  have h₂ := Nat.clog_mono_right 2 h₁
  simp only [lagCost]
  gcongr

/-- For every admissible choice of the competing indices. The winners
are witnesses from their displayed formulas, not lower bounds on MF-01. -/
theorem three_winners :
    (∀ L, dyadic L ≤ dyadic 1 →
      directCost 0 < chebCost L ∧ directCost 0 < lagCost L) ∧
    (∀ n L, 5/32 ≤ (5/2)^n * dyadic 512 → dyadic L ≤ dyadic 512 →
      chebCost 512 < directCost n ∧ chebCost 512 < lagCost L) ∧
    (∀ n L, 5/32 ≤ (5/2)^n * dyadic (2^100) → dyadic L ≤ dyadic (2^100) →
      lagCost (2^100) < directCost n ∧ lagCost (2^100) < chebCost L) := by
  refine ⟨fun _ h => ?_, fun _ _ hn h => ?_, fun _ _ hn h => ?_⟩
  · exact ⟨direct_wins.2.1.trans_le (cheb_mono (dyadic_le.mp h)),
      direct_wins.2.2.trans_le (lag_mono (dyadic_le.mp h))⟩
  · exact ⟨(cheb_wins hn).1, (cheb_wins hn).2.trans_le (lag_mono (dyadic_le.mp h))⟩
  · exact ⟨(lag_wins hn).1, (lag_wins hn).2.trans_le (cheb_mono (dyadic_le.mp h))⟩

theorem winner_costs :
    directCost 0 = 6 ∧ chebCost 512 = 650 ∧ lagCost (2^100) = 2^100 + 3260 := by
  have hc : Nat.clog 2 (512-12) = 9 :=
    le_antisymm (Nat.clog_le_of_le_pow (by norm_num))
      ((Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by norm_num : 2^8 < 512-12))
  have hb : Nat.clog 2 (2^100+1) = 101 :=
    le_antisymm (Nat.clog_le_of_le_pow (by norm_num))
      ((Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by norm_num : 2^100 < 2^100+1))
  have hp : Nat.clog 2 (16*(4*101+18)^2) = 22 :=
    le_antisymm (Nat.clog_le_of_le_pow (by norm_num))
      ((Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by norm_num : 2^21 < 16*(4*101+18)^2))
  simp only [directCost, chebCost, lagCost, hc, hb, hp]
  norm_num

/-- No large circuit is enumerated. One branch and one set of
weights suffice for all three examples, in every P1 presentation. -/
theorem common_witness {M k : ℕ} {Q : Type*} [TopologicalSpace Q]
    {q : Q → Params M} (hq : Presents id q) (hm : 2^100 + 3260 + 8*k ≤ M) :
    ∃ c : Branch q, ∃ d : ConnectedComponents (stableCore (finiteOutput M 0)),
      branchWeights q c ⊆ stableComponentSet (finiteOutput M 0) d ∧
      ∃ x ∈ componentSet (finiteOutput M 0 ∘ q) c, ∃ ε < accuracy k,
        ∀ L ∈ ({1, 512, 2^100} : Set ℕ), Fits (program M (q x)) (dyadic L) ε := by
  obtain ⟨c, d, hsub, x, hx, ε, he, hf⟩ := one_branch (k := k) hq (by omega)
  refine ⟨c, d, hsub, x, hx, ε, he, ?_⟩
  intro L hL
  apply hf
  simp only [mem_insert_iff, mem_singleton_iff] at hL
  rcases hL with rfl | rfl | rfl
  · exact Or.inl ⟨0, by rw [winner_costs.1]; omega, direct_wins.1⟩
  · exact Or.inr (Or.inl ⟨512, by rw [winner_costs.2.1]; omega, le_rfl⟩)
  · exact Or.inr (Or.inr ⟨2^100, by rw [winner_costs.2.2]; exact hm, le_rfl⟩)

end SignCompetition.Routes
