module

public import FixedXC.Saving
public import FixedXC.PowerBounds
public import FixedXC.Gap

/-! Power savings for bounded linear extensions, nonnegative rank, and
the width of a fixed menu. Every exponent depends only on the rank bound. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC

open PolygonXC Power
variable {n j d r k : ℕ}

def gain (r : ℕ) := 1 / (denom (multiplier r) : ℝ)

theorem gain_pos (r : ℕ) : 0 < gain r := by
  unfold gain
  linarith only [exponent_lt_one (multiplier r)]

theorem gain_le_half (r : ℕ) : gain r ≤ 1/2 := by
  unfold gain
  linarith only [exponent_ge_half (multiplier r)]

theorem power_factorization {J : Type} (hn : 0 < n) (A : Matrix (Fin n) J ℝ)
    (hnn : ∀ i j, 0 ≤ A i j) (hr : A.rank ≤ r) :
    ∃ m : ℕ, (m : ℝ) ≤ 2 * (n : ℝ) ^ (1 - gain r) ∧
      ∃ (U : Matrix (Fin n) (Fin m) ℝ) (V : Matrix (Fin m) J ℝ),
        (∀ i k, 0 ≤ U i k) ∧ (∀ k j, 0 ≤ V k j) ∧ A = U * V :=
  Power.factor (geometric r) hn A hnn hr

theorem power_vertices (hn : 0 < n) (p : Fin n → Point d) :
    ∃ m : ℕ, (m : ℝ) ≤ 2 * (n : ℝ) ^ (1 - gain (d+1)) ∧
      HasExtendedFormulation (convexHull ℝ (Set.range p)) m :=
  Power.vertices (geometric _) hn p

theorem power_facets (hn : 0 < n)
    {P : Set (Point d)} {S : AffineSubspace ℝ (Point d)}
    {f : Fin n → Point d →ₗ[ℝ] ℝ} {b : Fin n → ℝ} (hne : P.Nonempty)
    (hb : Bornology.IsBounded P) (hp : Presented P S f b) :
    ∃ m : ℕ, (m : ℝ) ≤ 2 * (n : ℝ) ^ (1 - gain (d+1)) ∧ HasExtendedFormulation P m :=
  Power.facets (geometric _) hn hne hb hp

theorem power_menu (hn : 0 < n) (hj : 1 ≤ j) (hk : n ≤ j*k) (r : ℕ) :
    ∃ w : ℕ, (w : ℝ) ≤ 2 * (k : ℝ) ^ (1 - gain r) ∧ Feasible r n w j := by
  let _ : NeZero n := ⟨hn.ne'⟩
  have hk' : 0 < k := Nat.pos_of_ne_zero (fun he => by rw [he,mul_zero] at hk; omega)
  exact ⟨worstRank r k, worst_matrices (geometric r) hk', menu_upper hj hk le_rfl⟩

/-- A common exponent strictly below one for the three worst-case functions. -/
theorem fixed_dimension_power (d : ℕ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1/2 ∧ ∀ n : ℕ, 0 < n →
      (worst d n : ℝ) ≤ 2 * (n : ℝ) ^ (1 - η) ∧
      (worstFacets d n : ℝ) ≤ 2 * (n : ℝ) ^ (1 - η) ∧
      (worstRank (d+1) n : ℝ) ≤ 2 * (n : ℝ) ^ (1 - η) :=
  ⟨gain (d+1),gain_pos _,gain_le_half _,fun _ hn =>
    ⟨worst_vertices (geometric _) hn, worst_facets (geometric _) hn,
      worst_matrices (geometric _) hn⟩⟩

theorem fixed_dimension_range (hd : 2 ≤ d) (hn : d+1 ≤ n) :
    2 * Real.sqrt ((d : ℝ) * n) - d - 1 ≤ worst d n ∧
    (worst d n : ℝ) ≤ 2 * (n : ℝ) ^ (1 - gain (d+1)) :=
  ⟨worst_lower hd hn,worst_vertices (geometric _) (by omega)⟩

end FixedXC
