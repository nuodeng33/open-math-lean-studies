import AbelTrace

/-! An invariant normal-form span for a commutator of rank at most one. -/

noncomputable section

namespace KSAbel

open LinearMap

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V]
variable (A B : Module.End K V) (v : V) (φ : V →ₗ[K] K)

theorem commute_column
    (h : A * B - B * A = φ.smulRight v)
    (i : ℕ) (hi : ∀ j : ℕ, (A ^ i) ((B ^ j) v) = (B ^ j) ((A ^ i) v))
    (j : ℕ) :
    A ((B ^ j) ((A ^ i) v)) = (B ^ j) (A ((A ^ i) v)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have t := DFunLike.congr_fun h ((B ^ j) ((A ^ i) v))
    rw [LinearMap.sub_apply, smulRight_apply, moments A B v φ h i hi j, zero_smul,
      mul_apply_eq_comp, mul_apply_eq_comp, ih, sub_eq_zero] at t
    rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp B, t]

theorem commute_grid
    (h : A * B - B * A = φ.smulRight v)
    (i j : ℕ) : (A ^ i) ((B ^ j) v) = (B ^ j) ((A ^ i) v) := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, commute_column A B v φ h i ih,
      mul_apply_eq_comp]

theorem zero_grid
    (h : A * B - B * A = φ.smulRight v)
    (i j : ℕ) : φ ((B ^ j) ((A ^ i) v)) = 0 :=
  moments A B v φ h i (commute_grid A B v φ h i) j

def grid : Submodule K V :=
  Submodule.span K {x : V | ∃ i j : ℕ, x = (B ^ j) ((A ^ i) v)}

omit [FiniteDimensional K V] [CharZero K] in
theorem in_grid (i j : ℕ) : (B ^ j) ((A ^ i) v) ∈ grid A B v :=
  Submodule.subset_span ⟨i, j, rfl⟩

theorem grid_ker (h : A * B - B * A = φ.smulRight v) :
    grid A B v ≤ ker φ := by
  apply Submodule.span_le.mpr
  rintro x ⟨i,j,rfl⟩
  exact mem_ker.mpr (zero_grid A B v φ h i j)

theorem grid_first (h : A * B - B * A = φ.smulRight v) :
    grid A B v ≤ (grid A B v).comap A := by
  apply Submodule.span_le.mpr
  rintro x ⟨i,j,rfl⟩
  apply Submodule.mem_comap.mpr
  rw [commute_column A B v φ h i (commute_grid A B v φ h i) j,
    ← mul_apply_eq_comp A (A ^ i), ← pow_succ']
  exact in_grid A B v (i+1) j

omit [FiniteDimensional K V] [CharZero K] in
theorem grid_second :
    grid A B v ≤ (grid A B v).comap B := by
  apply Submodule.span_le.mpr
  rintro x ⟨i,j,rfl⟩
  apply Submodule.mem_comap.mpr
  rw [← mul_apply_eq_comp, ← pow_succ']
  exact in_grid A B v i (j+1)

theorem commute_of_irreducible
    (h : A * B - B * A = φ.smulRight v)
    (irr : ∀ U : Submodule K V, U ≤ U.comap A → U ≤ U.comap B → U = ⊥ ∨ U = ⊤) :
    A * B = B * A := by
  apply sub_eq_zero.mp
  rw [h]
  rcases irr _ (grid_first A B v φ h) (grid_second A B v) with empty | full
  · have hv : v ∈ grid A B v := by simpa using in_grid A B v 0 0
    rw [empty, Submodule.mem_bot] at hv
    ext x
    simp [hv]
  · have hh := grid_ker A B v φ h
    rw [full] at hh
    ext x
    have hx : φ x = 0 := mem_ker.mp (hh (show x ∈ (⊤ : Submodule K V) from trivial))
    simp [hx]

end KSAbel