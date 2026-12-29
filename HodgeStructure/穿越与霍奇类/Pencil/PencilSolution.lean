import PencilFlow

open Module PowerSeries Matrix
noncomputable section
namespace PencilRows

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι]
  (d : Derivation ℤ K K) (A : Matrix ι ι K)

def System (v : ι → K) (y : ι → PowerSeries K) : Prop :=
  (∀ i, constantCoeff (y i) = v i) ∧
  ∀ i, derivative (y i) = ∑ j, taylorMap d (A i j) * y j

def observe (r : ι → K) (y : ι → PowerSeries K) :=
  ∑ i, taylorMap d (r i) * y i

theorem determinate {v : ι → K} {y y' : ι → PowerSeries K}
    (hy : System d A v y) (hz : System d A v y') : y = y' := by
  have h : ∀ n i, coeff n (y i) = coeff n (y' i) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro i
      cases n with
      | zero => rw [coeff_zero_eq_constantCoeff,hy.1,hz.1]
      | succ m =>
        have hne : (↑m+1 : K) ≠ 0 := by
          rw [← Nat.cast_succ]
          exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
        apply mul_right_cancel₀ hne
        rw [← coeff_derivative, ← coeff_derivative,hy.2,hz.2,map_sum,map_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [coeff_mul,coeff_mul]
        apply Finset.sum_congr rfl
        intro p hp
        have hb := Finset.mem_antidiagonal.mp hp
        rw [ih p.2 (by omega)]
  exact funext fun i => PowerSeries.ext fun n => h n i

theorem existence (v : ι → K) : ∃! y, System d A v y := by
  classical
  have h : System d A v (solution d A v) := ⟨initial d A v,equation d A v⟩
  exact ⟨solution d A v,h,fun _ h' => determinate d A h' h⟩

theorem observe_eq {v : ι → K} {y : ι → PowerSeries K}
    (hy : System d A v y) (r : ι → K) :
    observe d r y = evolution d A v r := by
  classical
  have h : System d A v (solution d A v) := ⟨initial d A v,equation d A v⟩
  rw [determinate d A hy h]
  exact (combine d A v r).symm

/-- Any actual solution of the power-series system is certified by
r-a successive derivatives, starting with the observation itself. -/
theorem finite_solution_check (S : Set (ι → K)) {v : ι → K}
    {y : ι → PowerSeries K} (hy : System d A v y) :
    (∀ r ∈ S, observe d r y = 0) ↔
     ∀ r ∈ S, ∀ n ≤ Fintype.card ι - finrank K (Submodule.span K S),
       coeff n (observe d r y) = 0 := by
  simp only [observe_eq d A hy]
  have hf : Evolves (connection d A) (evalRow v) (evolution d A v) :=
    expAdd_flow _ _
  simpa only [budget,finrank_pi] using finite_iff _ _ S hf

end PencilRows
end