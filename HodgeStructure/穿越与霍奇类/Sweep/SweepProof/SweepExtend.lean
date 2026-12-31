import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel

/-!
The two projections used in the sweep have different kernels.
This file handles the first projection at the level of actual crossed
homomorphisms. The map of the fibre group need not be injective.
-/

namespace Sweep

variable {F G B V : Type*} [Group F] [Group G] [Group B] [AddCommGroup V]
    [DistribMulAction B V]

/-- Inhomogeneous one-cocycle for an action through the base group. -/
def Coc (r : G →* B) (d : G → V) : Prop :=
  ∀ x y, d (x*y) = d x + r x • d y

variable [MulAction G F]

/-- Crossed module, with the two identities written without inverses. -/
structure Crossed (i : F →* G) : Prop where
  equiv : ∀ (g : G) (x : F), i (g • x)*g = g*i x
  inner : ∀ x y : F, (i x • y)*x = x*y

/-- No constant section on a fibre. -/
def NoFix (i : F →* G) (r : G →* B) (V : Type*) [AddCommGroup V]
    [DistribMulAction B V] : Prop :=
  ∀ v : V, (∀ x : F, r (i x) • v = v) → v = 0

/-- Transport of the chosen representative differs by a coboundary. -/
def Transport (i : F →* G) (r : G →* B) (u : F → V) (g : G) (w : V) : Prop :=
  ∀ x : F, u (g • x) + r (i (g • x)) • w = w + r g • u x

variable {i : F →* G} {r : G →* B} {u : F → V}

theorem unique (h : NoFix i r V) {g : G} {a b : V}
    (ha : Transport i r u g a) (hb : Transport i r u g b) : a = b := by
  apply sub_eq_zero.mp
  apply h
  intro x
  have eq := congrArg₂ (· - ·) (ha (g⁻¹ • x)) (hb (g⁻¹ • x))
  rw [smul_inv_smul] at eq
  rw [smul_sub]
  simpa only [add_sub_add_left_eq_sub, add_sub_add_right_eq_sub] using eq

theorem compose (c : Crossed i) {g h : G} {a b : V}
    (ha : Transport i r u g a) (hb : Transport i r u h b) :
    Transport i r u (g*h) (a + r g • b) := by
  intro x
  have eq : r (i (g • (h • x))) * r g = r g * r (i (h • x)) := by
    rw [← map_mul, c.equiv, map_mul]
  rw [mul_smul, smul_add, ← add_assoc, ha, ← mul_smul, eq, mul_smul,
    add_assoc, ← smul_add, hb, smul_add, map_mul, mul_smul, add_assoc]

theorem inner (c : Crossed i) (hu : Coc (r.comp i) u) (x : F) :
    Transport i r u (i x) (u x) := by
  intro y
  have eq := congrArg u (c.inner x y)
  rw [hu, hu] at eq
  exact eq

theorem extend (c : Crossed i) (h : NoFix i r V) (hu : Coc (r.comp i) u)
    (hi : ∀ g : G, ∃ w : V, Transport i r u g w) :
    ∃ d : G → V, Coc r d ∧ (∀ x, d (i x) = u x) := by
  let d := fun g => Classical.choose (hi g)
  have hd : ∀ g, Transport i r u g (d g) := fun g => Classical.choose_spec (hi g)
  exact ⟨d, fun g k => unique h (hd (g*k)) (compose c (hd g) (hd k)),
    fun x => unique h (hd (i x)) (inner c hu x)⟩

end Sweep
