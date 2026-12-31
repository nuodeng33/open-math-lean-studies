import CycTable
import Mathlib.Algebra.Group.Hom.End

/-! Residual descent on a surface block, then the surviving third curve.
    The geometric inputs are listed explicitly. -/
namespace CycPair
open Finset CycGauge CycLevels

variable {N : ℕ} [NeZero N] {R : Type*} [AddCommGroup R]

structure Surface (N : ℕ) [NeZero N] (R : Type*) [AddCommGroup R] where
  act : ZMod N → R →+ R
  unit : ∀ r, act 0 r = r
  compose : ∀ i j r, act (i+j) r = act i (act j r)
  read : R →+ Row N
  compact : ∀ r, mass (read r) = 0
  onto : ∀ a, mass a = 0 → ∃ r, read r = a
  equi : ∀ i r k, read (act i r) k = read r (k+i)
  transfer : ∀ r, (∑ i, act i r) = 0 → level 1 (read r)

namespace Surface
variable (S : Surface N R)

def admissible (x : ZMod N → R) : Prop :=
  (∑ i, x i) = 0 ∧ ∀ i j, x (i+j) = S.act i (x j)

theorem orbit {x : ZMod N → R} (hx : S.admissible x) (i : ZMod N) :
    x i = S.act i (x 0) := by
  simpa only [add_zero] using hx.2 i 0

theorem forced {x : ZMod N → R} (hx : S.admissible x) : level 1 (S.read (x 0)) := by
  apply S.transfer
  simpa only [← S.orbit hx] using hx.1

theorem liftDiff (a : Row N) (ha : mass a = 0) :
    ∃ x, S.admissible x ∧ S.read (x 0) = diff a := by
  obtain ⟨r,hr⟩ := S.onto a ha
  let v := S.act 1 r - r
  refine ⟨fun i => S.act i v, ⟨?_, fun i j => S.compose i j v⟩,?_⟩
  · simp only [v,map_sub,← S.compose,sum_sub_distrib]
    apply sub_eq_zero.mpr
    exact Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun _ => rfl)
  · change S.read (S.act 0 v) = diff a
    rw [S.unit]
    funext k
    rw [show v = S.act 1 r - r from rfl,map_sub,Pi.sub_apply,S.equi,hr]
    rfl

theorem all (a : Row N) :
    (∃ x, S.admissible x ∧ S.read (x 0) = a) ↔ level 1 a := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact S.forced hx
  · rintro ⟨b,hb,rfl⟩
    exact S.liftDiff b hb

theorem classify {a b : Row N} (ha : mass a = 0) (hb : mass b = 0) :
    code a = code b ↔ ∃ x, S.admissible x ∧ S.read (x 0) = a-b := by
  rw [fibers ha hb,S.all]

theorem killed {a : Row N} (ha : mass a = 0) :
    ∃ x, S.admissible x ∧ S.read (x 0) = (N:ℤ) • a :=
  (S.all _).mpr (CycLevels.raise (base.mpr ha))

theorem full (v : ZMod N) :
    ∃ a : Row N, mass a = 0 ∧ code a = v ∧
      ∃ x, S.admissible x ∧ S.read (x 0) = (N:ℤ) • a := by
  obtain ⟨a,ha,hc⟩ := every v
  exact ⟨a,ha,hc,S.killed ha⟩

end Surface
end CycPair
