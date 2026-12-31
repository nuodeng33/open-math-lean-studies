import TraceGrid

/-! An array of solved Cech equations has zero pairing with any
transpose boundary supported on the triangle. -/
namespace RelativeDescent
open Finset

variable {V W K : Type*} [AddCommGroup V] [AddCommGroup W] [AddCommGroup K]
  {r : ℕ} {L : Layers V r} {x : ℕ → V}

def place (r : ℕ) (z : Grid V) (p k : ℕ) : V :=
  if p ≤ r then z p (k+1) else 0

namespace GridAdjoint

theorem vanishes (z : Grid V) (sol : Partial L x z r) (pos : 1 ≤ r)
    (p k : ℕ) (inside : p+k < r+1) :
    change L.toDifferential (place r z) p k = 0 := by
  have hp : p ≤ r := by omega
  by_cases eq : p = r
  · subst p
    have hk : k = 0 := by omega
    subst k
    simp only [change, place, ite_eq_left (le_refl r),
      ite_eq_right (show ¬ r+1 ≤ r by omega), map_zero, sub_zero]
    exact L.terminal x pos z sol
  · have h := sol.solved p (k+1) (by omega) (by omega) (by omega)
    simp only [change, place, ite_eq_left hp, ite_eq_left (show p+1 ≤ r by omega),
      h, Differential.step, sub_self]

variable (B : GridAdjoint L.toDifferential W K)

theorem exactZero (z : Grid V) (sol : Partial L x z r) (pos : 1 ≤ r)
    (y : Grid W) (support : ∀ p k, r+1 ≤ p+k → y p k = 0) :
    B.value (r+1) (place r z) (B.adj y) = 0 := by
  rw [B.summation _ _ _ (fun p ↦ support _ _ (by omega)) (fun k ↦ support _ _ (by omega))]
  apply Finset.sum_eq_zero
  intro p _
  apply Finset.sum_eq_zero
  intro k _
  by_cases hin : p+k < r+1
  · rw [vanishes _ sol pos p k hin]; simp
  · simp [support p k (by omega)]

theorem same (z : Grid V) (sol : Partial L x z r) (pos : 1 ≤ r)
    (v w : Grid W) (y : Grid W)
    (support : ∀ p k, r+1 ≤ p+k → y p k = 0)
    (diff : ∀ p k, v p k - w p k = B.adj y p k) :
    B.value (r+1) (place r z) v = B.value (r+1) (place r z) w := by
  apply sub_eq_zero.mp
  have h := B.exactZero _ sol pos y support
  simp only [value, ← diff, map_sub, Finset.sum_sub_distrib] at h
  exact h

def atRow (v : ℕ → W) : Grid W := fun p k ↦ if p = 0 then v k else 0
def atCol (v : ℕ → W) : Grid W := fun p k ↦ if k = 0 then v p else 0

theorem firstRow (z : Grid V) (sol : Partial L x z r) (v : ℕ → W) :
    B.value (r+1) (place r z) (atRow v) =
      ∑ k ∈ range (r+2), B.B (x (k+1)) (v k) := by
  unfold value
  rw [sum_eq_single 0]
  · simp [place, atRow, sol.origin]
  · intro i _ hi
    simp [atRow, hi]
  · simp

theorem firstColumn (z : Grid V) (v : ℕ → W) :
    B.value (r+1) (place r z) (atCol (fun i ↦ B.starT (v i))) =
      ∑ p ∈ range (r+1), B.B (L.t (z p 1)) (v p) := by
  unfold value
  rw [sum_range_succ]
  have hz : (∑ k ∈ range (r+1+1),
      B.B (place r z (r+1) k) (atCol (fun i ↦ B.starT (v i)) (r+1) k)) = 0 := by
    simp [place, show ¬ r+1 ≤ r by omega]
  rw [hz, add_zero]
  apply sum_congr rfl
  intro p hp
  have hl : p ≤ r := Nat.le_of_lt_succ (mem_range.mp hp)
  rw [sum_eq_single 0]
  · simp [place, hl, atCol, B.ht]
  · intro i _ hi
    simp [atCol, hi]
  · simp

theorem transfer (z : Grid V) (sol : Partial L x z r) (pos : 1 ≤ r)
    (v w : ℕ → W) (y : Grid W)
    (support : ∀ p k, r+1 ≤ p+k → y p k = 0)
    (diff : ∀ p k, atRow v p k - atCol (fun i ↦ B.starT (w i)) p k = B.adj y p k) :
    (∑ k ∈ range (r+2), B.B (x (k+1)) (v k)) =
       ∑ p ∈ range (r+1), B.B (L.t (z p 1)) (w p) := by
  rw [← B.firstRow _ sol, ← B.firstColumn]
  exact B.same _ sol pos _ _ y support diff

end GridAdjoint
end RelativeDescent
