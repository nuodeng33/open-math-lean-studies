import HodgeWindowDifferential

namespace HodgeWindow

variable {A : Type*} [AddCommGroup A] {P : Frame A}

variable (D : First P)

theorem proj_zero (x : A) : proj D x = 0 ↔ ∃ y : A, D.d y = x :=
  QuotientAddGroup.eq_zero_iff x

theorem iter_class (n : ℕ) (x : A) :
    (nextL D)^[n] (proj D x) = proj D (P.L^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, on_class,
      Function.iterate_succ_apply']

theorem lift_cycle (n : ℕ) {x : A} (hx : x ∈ P.wt n) (hd : D.d x = 0) :
    ∃ y : A, (y ∈ P.wt (-(n : ℤ)) ∧ D.d y = 0) ∧ P.L^[n] y = x := by
  obtain ⟨y,hy,he⟩ := P.cover n hx
  refine ⟨y, ⟨hy, P.detect _ (D.grade hy) ?_⟩, he⟩
  rw [← commute D.d P P D.link, he, hd]

theorem homogeneous_preimage {i : ℤ} {x : A} (hx : x ∈ P.wt i)
    (hz : proj D x = 0) : ∃ y ∈ P.wt i, D.d y = x := by
  obtain ⟨y, hy⟩ := (proj_zero D x).mp hz
  exact ⟨D.part i y, D.lands i y, (D.project i y).trans
    ((congrArg (D.part i) hy).trans (D.stay hx))⟩

end HodgeWindow
