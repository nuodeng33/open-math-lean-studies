import Mathlib.Algebra.Module.LinearMap.Basic

namespace KSRootLift

variable {R U M V : Type} [CommRing R]
  [AddCommGroup U] [AddCommGroup M] [AddCommGroup V]
  [Module R U] [Module R M] [Module R V]

/-- A contraction for deletion maps gives control after adding insertion maps. -/
structure Window (d b : U →ₗ[R] M) (e c : M →ₗ[R] V) (h : M →ₗ[R] U)
    (k : V →ₗ[R] M) : Prop where
  pure : ∀ x, d (h x) + k (e x) = x
  full : ∀ y, (e+c) ((d+b) y) = 0

variable {d b : U →ₗ[R] M} {e c : M →ₗ[R] V} {h : M →ₗ[R] U} {k : V →ₗ[R] M}

def tail (b : U →ₗ[R] M) (c : M →ₗ[R] V)
    (h : M →ₗ[R] U) (k : V →ₗ[R] M) : M →ₗ[R] M :=
  b.comp h + k.comp c

theorem closed_step (w : Window d b e c h k) {x : M} (cl : (e+c) x = 0) :
    (d+b) (h x) = x + tail b c h k x := by
  have ne : e x = -c x := eq_neg_of_add_eq_zero_left cl
  have h0 := w.pure x
  rw [ne,map_neg,← sub_eq_add_neg] at h0
  change d (h x) + b (h x) = x + (b (h x) + k (c x))
  rw [sub_eq_iff_eq_add.mp h0,add_assoc,add_comm (k (c x))]

theorem next_closed (w : Window d b e c h k) {x : M} (cl : (e+c) x = 0) :
    (e+c) (tail b c h k x) = 0 := by
  have eq := w.full (h x)
  rw [closed_step w cl,map_add,cl,zero_add] at eq
  exact eq

theorem backward (w : Window d b e c h k) (n : ℕ)
    {x : M} (cl : (e+c) x = 0)
    (nil : (tail b c h k)^[n] x = 0) :
    ∃ y, (d+b) y = x := by
  induction n generalizing x with
  | zero =>
    have z : x = 0 := nil
    exact ⟨0,by rw [z,map_zero]⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply] at nil
    obtain ⟨v,hv⟩ := ih (next_closed w cl) nil
    refine ⟨h x - v,?_⟩
    rw [map_sub,hv,closed_step w cl,add_sub_cancel_right]

end KSRootLift