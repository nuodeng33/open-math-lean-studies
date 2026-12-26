module

public import RankCompetition.TR05.Decline
public import RankCompetition.TR05.Capacity

/-!
A sharper independence criterion, derived by summing the strictly
decreasing increments before the span fills the ambient space.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset StructureCompetition.RealProjection
open scoped Classical
namespace RankCompetition.TR05.Group.Growth

variable {X D V : Type} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup D] [Module ℝ D] [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ D] [FiniteDimensional ℝ V]
variable (T : X → D →ₗ[ℝ] V) {n : ℕ}

omit [FiniteDimensional ℝ X] [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ D] in
theorem total_upper (n : ℕ) (x : Fin n → X) :
    finrank ℝ (assemble T x).range ≤ total T n := by
  apply le_csSup
  · refine ⟨finrank ℝ V,?_⟩
    rintro _ ⟨u,rfl⟩
    exact Submodule.finrank_le _
  exact ⟨x,rfl⟩

theorem many_independent (hp : ∀ u, PMap (fun x => T x u)) {a : X}
    (ha : Function.Injective (T a))
    (hc : ∀ j, total T j < finrank ℝ V → NoCommon T j)
    (h : 2*((n-1)*finrank ℝ D) + (finrank ℝ D-1)*finrank ℝ D < 2*finrank ℝ V) :
    General (fun x : Fin n → X => Function.Injective (assemble T x)) := by
  have wz : total T 0 = 0 := by
    obtain ⟨x,hx⟩ := (total_general T hp 0).some
    have := (assemble T x).finrank_range_le
    rw [hx,finrank_pi_fintype] at this
    simpa using this
  have base (j : ℕ) : total T j ≤ total T (j+1) ∧
      total T (j+1) ≤ total T j + finrank ℝ D := by
    obtain ⟨z,h₁,h₂,_⟩ := (step_general T hp j).some
    exact ⟨h₁,h₂.trans (Nat.add_le_add_left (T z).finrank_range_le _)⟩
  have he : total T n = n*finrank ℝ D := by
    cases n with
    | zero => simpa using wz
    | succ j =>
      exact linear_phase (total T) wz (fun i => (base i).1) (fun i => (base i).2)
        (fun i hi => decline T hp ha (hc i hi)) j h
  refine (total_general T hp n).mono ?_
  intro x hx
  have hu := (assemble T x).finrank_range_add_finrank_ker
  rw [hx,he,finrank_pi_fintype] at hu
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hu
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))

end RankCompetition.TR05.Group.Growth
