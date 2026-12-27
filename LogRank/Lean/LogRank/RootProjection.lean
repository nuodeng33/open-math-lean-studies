module

public import LogRank.EntropyFactors

/-! Split a matrix through the orthogonal projector onto its
weighted column space. The two traces are computed separately. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open Finset LogRank.Positive
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {W : X → Y → ℝ} {p u : X → ℝ} {q v : Y → ℝ}
    {f : X → Y → Bool} {b : Bool} {H : ℕ}

open Matrix

def rootProb (p : X → ℝ) (x : X) := Real.sqrt (p x / Fintype.card X)

theorem root_pos (h : ∀ x, 0 < p x) (x : X) : 0 < rootProb p x :=
  Real.sqrt_pos.mpr (div_pos (h x) (by positivity))

omit [Nonempty X] in
theorem weighted_second (hp : Law p) (u : X → ℝ) :
    second p u = ∑ x, (rootProb p x * u x)^2 := by
  rw [second,avg,sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_pow,rootProb,Real.sq_sqrt (_root_.div_nonneg (hp.pos i) (by positivity))]
  ring

omit [Nonempty X] [Nonempty Y] in
theorem total_second (hp : Law p) (hq : Law q) (W : X → Y → ℝ) :
    expectation (W*W) p q =
      ∑ x, ∑ y, (rootProb p x * rootProb q y * W x y)^2 := by
  unfold expectation area mass box
  rw [sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_div]
  refine sum_congr rfl fun j _ => ?_
  simp only [Pi.mul_apply,pair,mul_pow,rootProb,
    Real.sq_sqrt (_root_.div_nonneg (hp.pos i) (by positivity : 0 ≤ (Fintype.card X:ℝ))),
    Real.sq_sqrt (_root_.div_nonneg (hq.pos j) (by positivity : 0 ≤ (Fintype.card Y:ℝ)))]
  simp only [div_eq_mul_inv,mul_inv]
  ring

omit [Nonempty X] [Nonempty Y] in
theorem row_projector (W : X → Y → ℝ) (p : X → ℝ) :
    ∃ P : Matrix X X ℝ, (∑ i, ∑ j, P i j ^ 2) ≤ ((Matrix.of W).rank:ℝ) ∧
      ∀ x y, (∑ i, P x i * (rootProb p i * W i y)) = rootProb p x * W x y := by
  classical
  let A := diagonal (rootProb p) * Matrix.of W
  obtain ⟨P,he,hp⟩ := OrthogonalBound.make A
  refine ⟨P,hp.le.trans (Nat.cast_le.mpr (rank_mul_le_right _ _)),?_⟩
  intro x y
  have hh := congrArg (fun M : Matrix X Y ℝ => M x y) he
  change (P*A) x y = A x y at hh
  rw [Matrix.mul_apply] at hh
  simp only [A,diagonal_mul,of_apply] at hh
  exact hh

end LogRank.Signal
