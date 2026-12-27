module

public import LogRank.MarginEnergy

/-! Simultaneous transfer to the two trimmed sets, preserving
the ratio up to an absolute factor. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open Finset LogRank.Positive
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Nonempty X] [Nonempty Y] [Nonempty I] [Nonempty J]
    {p u : X → ℝ} {q v : Y → ℝ} {a w : I → ℝ} {c z : J → ℝ}
    {l : I → X} {r : J → Y} {f : X → Y → Bool} {b : Bool} {H L R : ℕ}

open Correlation
variable {e : ℝ} {K n : ℕ}

omit [Nonempty I] [Nonempty J] in
theorem Quiet.regular (ho : Quiet f b e H p q)
    (tx : Retained l a p (e/128)) (ty : Retained r c q (e/128))
    {m : ℝ} (hx : ∀ i, |Real.log (p (l i))| ≤ m)
    (hy : ∀ j, |Real.log (q (r j))| ≤ m) (hh : 1024*(m+3) ≤ (H:ℝ)) :
    Regular (fun i j => f (l i) (r j)) b a c e (expectation (bad f b) p q) := by
  refine ⟨ho.pos,ho.half,ho.rates.1,ho.rates.2,fun i => ?_,fun j => ?_⟩
  · have hu := row_near ho.best ho.paid ho.pos (hx i) hh
    have hv := ty.field_change f b (l i)
    apply (abs_sub_le _ (field (bad f b) q (l i)) _).trans
    exact (add_le_add hv hu).trans_eq (by ring)
  have hm : Opt (gain (Function.swap f) b e H) q p := ho.best.swap
  have hu := row_near hm (by rw [add_comm]; exact ho.paid) ho.pos (hy j) hh
  change |field (Function.swap (bad f b)) p (r j) -
    expectation (Function.swap (bad f b)) q p| ≤ _ at hu
  rw [expectation_swap] at hu
  have hv := tx.field_change (Function.swap f) b (r j)
  apply (abs_sub_le _ (field (Function.swap (bad f b)) p (r j)) _).trans
  exact (add_le_add hv hu).trans_eq (by ring)

theorem Quiet.restrict_ratio (ho : Quiet f b e H p q)
    (tx : Retained l a p (e/128)) (ty : Retained r c q (e/128))
    (hr : Regular (fun i j => f (l i) (r j)) b a c e (expectation (bad f b) p q))
    (hh : 256*L ≤ H) : Restrained (fun i j => f (l i) (r j)) b a c L := by
  intro w z hw hz
  have he := hr.kept tx.small ty.small
  have hd := add_nonneg (hw.relative_nonneg tx.small tx.source)
    (hz.relative_nonneg ty.small ty.source)
  rcases le_total (difference (bad (fun i j => f (l i) (r j)) b) a c w z) 0 with h|h
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) h).trans
      (mul_nonneg (by linarith only [he,ho.pos]) hd)
  have hm := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hh) h
  push_cast at hm
  linarith only [ho.transfer tx.toLifted ty.toLifted hw hz,hm,
    mul_le_mul_of_nonneg_right he hd]

end LogRank.Signal
