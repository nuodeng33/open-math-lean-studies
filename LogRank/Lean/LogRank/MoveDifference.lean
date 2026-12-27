module

public import LogRank.MoveEntropy

/-! Both changes act only on the mixed part. The entropy obstruction
therefore survives a change to dominated priors and local input maps. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open Finset LogRank.Positive
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Nonempty X] [Nonempty Y] [Nonempty I] [Nonempty J]
    {p u : X → ℝ} {q v : Y → ℝ} {a w : I → ℝ} {c z : J → ℝ}
    {l : I → X} {r : J → Y} {f : X → Y → Bool} {b : Bool} {H L R : ℕ}

omit [Nonempty I] [Nonempty Y] in
theorem expect_move (W : X → Y → ℝ) (l : I → X) (p : X → ℝ)
    (a w : I → ℝ) (q : Y → ℝ) :
    expectation W (move l p a w) q = expectation W p q +
      (expectation (fun i y => W (l i) y) w q -
        expectation (fun i y => W (l i) y) a q)/4 := by
  simp only [expectation_field]
  exact mean_move _ _ _ _ _

omit [Nonempty J] [Nonempty X] in
theorem expect_move_right (W : X → Y → ℝ) (r : J → Y) (p : X → ℝ)
    (q : Y → ℝ) (c z : J → ℝ) :
    expectation W p (move r q c z) = expectation W p q +
      (expectation (fun x j => W x (r j)) p z -
        expectation (fun x j => W x (r j)) p c)/4 := by
  rw [← expectation_swap W p (move r q c z),expect_move,expectation_swap W p q]
  rw [← expectation_swap (fun x j => W x (r j)) p z,
    ← expectation_swap (fun x j => W x (r j)) p c]

omit [Nonempty I] [Nonempty J] in
theorem difference_move (W : X → Y → ℝ) (l : I → X) (r : J → Y)
    (p : X → ℝ) (q : Y → ℝ) (a w : I → ℝ) (c z : J → ℝ) :
    16 * difference W p q (move l p a w) (move r q c z) =
      difference (fun i j => W (l i) (r j)) a c w z := by
  unfold difference
  simp only [expect_move,expect_move_right]
  ring

theorem Quiet.transfer {e : ℝ} (hc : Quiet f b e H p q)
    (tx : Lifted l a p) (ty : Lifted r c q) (hw : Law w) (hz : Law z) :
    (H:ℝ) * difference (bad (fun i j => f (l i) (r j)) b) a c w z ≤
      32*e * (relative w a + relative z c) := by
  have hh : (H:ℝ) * difference (bad f b) p q (move l p a w) (move r q c z) ≤
      8*e*(relative (move l p a w) p + relative (move r q c z) q) :=
    hc.control _ _ (tx.move_law hw) (ty.move_law hz)
  change (H:ℝ) * difference (fun i j => bad f b (l i) (r j)) a c w z ≤ _
  rw [← difference_move]
  linarith only [hh,mul_le_mul_of_nonneg_left
    (add_le_add (tx.move_relative hw) (ty.move_relative hz)) hc.pos.le]

end LogRank.Signal
