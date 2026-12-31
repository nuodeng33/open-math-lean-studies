import PoleLiftProbe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PoleLift

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

variable (T : Window A B C)

/-- The components of the input have a common upper bound in the integer grading.
Only the equations on the ray through weight zero will be needed. -/
def ExactOne (d : ℤ) (t : C) : Prop :=
  ∃ (β : ℤ → B) (N : ℕ), (∀ i > (N:ℤ), β i = 0) ∧
    ∀ i, T.u (β i) + T.v (β (i-d)) = if i = 0 then t else 0

theorem extract_ray {d : ℤ} (h : 0 < d) {t : C} (g : ExactOne T d t) :
    Tail T t := by
  obtain ⟨β,N,u,e⟩ := g
  refine ⟨β (0-d),fun i => β (i*d),N+1,?_,?_,?_⟩
  · apply u
    push_cast
    nlinarith [show 0 ≤ (N:ℤ) by omega]
  · intro i _
    have hpos : 0 < ((i:ℤ)+1)*d := mul_pos (by omega) h
    have k := e (((i:ℤ)+1)*d)
    rw [ite_eq_right hpos.ne',show ((i:ℤ)+1)*d-d = i*d by ring] at k
    push_cast
    exact k
  · simpa using e 0

theorem actual_zero {d : ℤ} (h : 0 < d) {t : C} (g : ExactOne T d t) :
    ∃ z, T.v z = t :=
  (tail_iff T t).mp (extract_ray T h g)

variable {T} {I L D : Type*} [AddCommGroup L] [AddCommGroup D]
variable (P : Probe T I L D)

theorem exact_recovery {d : ℤ} (h : 0 < d) (x y : L)
    (e : ExactOne T d (P.lifts x - P.lifts y)) : x = y :=
  single_eq P x y (extract_ray T h e)

theorem trivial_exact (d : ℤ) : ExactOne T d 0 := by
  exact ⟨fun _ => 0,0,fun _ _ => rfl,by intro i; simp⟩

theorem exact_iff {d : ℤ} (h : 0 < d) (x y : L) :
    ExactOne T d (P.lifts x - P.lifts y) ↔ x = y := by
  refine ⟨exact_recovery P h x y,?_⟩
  rintro rfl
  rw [sub_self]
  exact trivial_exact d

end PoleLift
