import HodgeWindowLift

namespace HodgeWindow

variable {A : Type*} [AddCommGroup A] {P : Frame A}

variable (D : First P)

theorem iter_sub (f : A →+ A) (n : ℕ) (x y : A) :
    f^[n] (x-y) = f^[n] x - f^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_sub]

theorem detect_class (n : ℕ) {x : A} (hx : x ∈ P.wt (-(n : ℤ)))
    (hz : proj D (P.L^[n] x) = 0) : proj D x = 0 := by
  have ha : P.L^[n] x ∈ P.wt (n : ℤ) := by
    have h := step P hx n
    rwa [show -(n : ℤ) + 2 * n = n by omega] at h
  obtain ⟨y,hy,he⟩ := homogeneous_preimage D ha hz
  obtain ⟨z,hz',rfl⟩ := P.cover n hy
  apply (proj_zero D x).mpr
  refine ⟨z, sub_eq_zero.mp (P.detect n ((P.wt _).sub_mem (D.grade hz') hx) ?_)⟩
  rw [iter_sub, ← commute D.d P P D.link, he, sub_self]

def page : Frame (ambient D) where
  wt := column D
  L := nextL D
  bound := P.bound
  low h hx := by
    obtain ⟨y,⟨hy,_⟩,rfl⟩ := (represents D).mp hx
    rw [P.low h hy, map_zero]
  shift hx := by
    obtain ⟨y,⟨hy,hz⟩,rfl⟩ := (represents D).mp hx
    exact (represents D).mpr ⟨P.L y, ⟨P.shift hy, by
      rw [D.link, hz, map_zero]⟩, rfl⟩
  detect := by
    intro n x hx hz
    obtain ⟨y,⟨hy,_⟩,rfl⟩ := (represents D).mp hx
    rw [iter_class] at hz
    exact detect_class D n hy hz
  cover := by
    intro n x hx
    obtain ⟨y,⟨hy,hz⟩,rfl⟩ := (represents D).mp hx
    obtain ⟨z, h, rfl⟩ := lift_cycle D n hy hz
    exact ⟨proj D z, (represents D).mpr ⟨z,h,rfl⟩, iter_class D n z⟩

end HodgeWindow
