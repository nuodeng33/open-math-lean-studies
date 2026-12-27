module

public import FixedXC.DimensionBounds
public import FixedXC.FixedRank

/-! Exact bounded linear extensions in any fixed dimension and exact
nonnegative factorizations over the reals. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC

open Filter Asymptotics

theorem bounded_extensions (d s : ℕ) :
    ∀ n : ℕ, threshold (d+1) s + 1 ≤ n → ∀ p : Fin n → Point d,
      ∃ m : ℕ, s*m ≤ n ∧ HasExtendedFormulation (convexHull ℝ (Set.range p)) m := by
  intro n hn p
  obtain ⟨P,hP⟩ := test_coordinates p
  obtain ⟨m,hm,hw⟩ := fixed_rank (d+1) s n (by omega) (Test p) (testColumn p)
    ⟨fun i j => j.property i,P,hP⟩
  exact ⟨m,hm,formulation_of_test_width (by omega) p hw⟩

theorem sublinear_extensions (d : ℕ) :
    (fun n ↦ (worst d n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ)) :=
  (economy (d+1)).worst_littleO

theorem fixed_dimension_bounds (d : ℕ) (hd : 2 ≤ d) :
    (∀ n : ℕ, d+1 ≤ n → 2 * Real.sqrt ((d : ℝ) * n) - d - 1 ≤ worst d n) ∧
    (fun n ↦ (worst d n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ)) :=
  (economy (d+1)).worst_bounds hd

theorem sublinear_factorizations (r : ℕ) :
    (fun n ↦ (worstRank r n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ)) :=
  (economy r).worstRank_littleO

theorem exact_nonnegative_factorizations (r s : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (J : Type) (A : Matrix (Fin n) J ℝ),
    (∀ i j, 0 ≤ A i j) → A.rank ≤ r →
      ∃ m : ℕ, s * m ≤ n ∧ ∃ (U : Matrix (Fin n) (Fin m) ℝ) (V : Matrix (Fin m) J ℝ),
        (∀ i k, 0 ≤ U i k) ∧ (∀ k j, 0 ≤ V k j) ∧ A = U * V :=
  (economy r).factor s

end FixedXC
