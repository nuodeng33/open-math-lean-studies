module

public import Spectra.Sparse
public import RealDegrees.D21
public import RealDegrees.D22
public import RealDegrees.D23
public import RealDegrees.D24
public import RealDegrees.D25
public import RealDegrees.D26
public import RealDegrees.D27
public import RealDegrees.D28

/-! The six-product spectrum at each degree. Real density at degree 32 is left open. -/
@[expose] public section

namespace MultiplicationBudget.Spectra
open Polynomial AlgebraicBoundary

theorem through_twenty_eight {r : ℕ} (hr : r ≤ 28) : Universal 6 r := by
  by_cases small : r ≤ 20
  · exact through_twenty small
  have lo : 21 ≤ r := by omega
  interval_cases r
  · exact RealDegrees.D21.universal
  · exact RealDegrees.D22.universal
  · exact RealDegrees.D23.universal
  · exact RealDegrees.D24.universal
  · exact RealDegrees.D25.universal
  · exact RealDegrees.D26.universal
  · exact RealDegrees.D27.universal
  · exact RealDegrees.D28.universal

theorem thirty_or_less {r : ℕ} (hr : r ≤ 28 ∨ r = 30) : Universal 6 r := by
  rcases hr with h|rfl
  · exact through_twenty_eight h
  · exact thirty

theorem minimum_29 (p : ℝ[X]) (hp : p.natDegree = 29) :
    IsLeast {k | Computes (inputs ℝ) k p} 7 :=
  minimum_of_universal (through_twenty_eight le_rfl).one_more (fun _ hq _ => hole29 hq) p hp

theorem dense_minima :
    IsLeast {m | DenseAt m 29} 7 ∧ IsLeast {m | DenseAt m 30} 6 ∧
      IsLeast {m | DenseAt m 31} 7 :=
  ⟨dense_cost_seven (.inl rfl) (through_twenty_eight le_rfl).one_more,
    least_dense_30, dense_cost_seven (.inr rfl) thirty.one_more⟩

theorem power_of_allowed {r : ℕ} (h : allowedSix r) : Computes (inputs ℝ) 6 (X^r) :=
  suffices_power le_rfl (by simpa using h)

theorem six_pointwise {r : ℕ} (hr : 19 ≤ r) (hi : r ≤ 28)
    (h20 : r ≠ 20) (h24 : r ≠ 24) (p : ℝ[X]) (hp : p.natDegree = r) :
    IsLeast {k | Computes (inputs ℝ) k p} 6 := by
  refine ⟨through_twenty_eight hi p hp,fun k hk => ?_⟩
  by_contra! h
  have := below_six hk (by omega) hp
  omega

theorem exact_nonempty_iff (r : ℕ) :
    (exactOutputs 6 r).Nonempty ↔ allowedSix r := by
  refine ⟨?_,fun h => exact_at_power (power_of_allowed h)⟩
  rintro ⟨_,_,p,n,le,prog,deg,_⟩
  rw [← deg]
  exact degree_allowed_at_most_six le inputs_degree_le_one prog

theorem exact_iff_power (r : ℕ) :
    (exactOutputs 6 r).Nonempty ↔ Computes (inputs ℝ) 6 (X^r) :=
  ⟨fun h => power_of_allowed ((exact_nonempty_iff r).mp h),exact_at_power⟩

theorem open_iff (r : ℕ) :
    HasOpen 6 r ↔ r ≤ 28 ∨ r = 30 ∨ r = 32 := by
  refine ⟨fun h => degrees_of_identity_free h.noIdentity,?_⟩
  rintro (h|h|rfl)
  · exact (through_twenty_eight h).hasOpen
  · exact (thirty_or_less (Or.inr h)).hasOpen
  · exact hasOpen_32

theorem identity_free_iff (r : ℕ) :
    NoIdentity 6 r ↔ r ≤ 28 ∨ r = 30 ∨ r = 32 :=
  ⟨degrees_of_identity_free,fun h => ((open_iff r).mpr h).noIdentity⟩

theorem dense_iff (r : ℕ) :
    DenseAt 6 r ↔ r ≤ 28 ∨ r = 30 ∨ (r = 32 ∧ DenseAt 6 32) := by
  constructor
  · intro h
    rcases degrees_of_identity_free (of_dense h) with hr|hr|rfl
    · exact .inl hr
    · exact .inr (.inl hr)
    · exact .inr (.inr ⟨rfl,h⟩)
  · rintro (hr|hr|⟨rfl,h⟩)
    · exact (through_twenty_eight hr).dense
    · exact (thirty_or_less (Or.inr hr)).dense
    · exact h

theorem universal_iff (r : ℕ) :
    Universal 6 r ↔ r ≤ 28 ∨ r = 30 ∨ (r = 32 ∧ Universal 6 32) := by
  constructor
  · intro h
    rcases (open_iff r).mp h.hasOpen with hr|hr|rfl
    · exact .inl hr
    · exact .inr (.inl hr)
    · exact .inr (.inr ⟨rfl,h⟩)
  · rintro (hr|hr|⟨rfl,h⟩)
    · exact through_twenty_eight hr
    · exact thirty_or_less (Or.inr hr)
    · exact h

end MultiplicationBudget.Spectra
