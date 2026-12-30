import IsoChernLow
import Mathlib.Algebra.DualNumber

/-! Rational even Betti classes tested against one vector per surface,
modulo degree four on each surface. X, Y, Z square to zero. -/

noncomputable section
namespace IsoChern

abbrev Triple := DualNumber (DualNumber (DualNumber ℚ))

namespace Triple
open TrivSqZeroExt

def clearX (v : Triple) : Triple := inl v.fst
def clearY (v : Triple) : Triple := (inl v.fst.fst, inl v.snd.fst)
def clearZ (v : Triple) : Triple :=
  ((inl v.fst.fst.fst, inl v.fst.snd.fst), (inl v.snd.fst.fst, inl v.snd.snd.fst))

def x (v : Triple) : ℚ := v.snd.fst.fst
def y (v : Triple) : ℚ := v.fst.snd.fst
def xz (v : Triple) : ℚ := v.snd.fst.snd
def yz (v : Triple) : ℚ := v.fst.snd.snd

def xyz : Triple →ₗ[ℚ] ℚ where
  toFun v := v.snd.snd.snd
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem z_clear (v : Triple) : xyz (clearZ v) = 0 := rfl

theorem mul_anchored (u v : Triple) :
    xyz ((u - clearX u) * (v - clearY v)) = xz u * y v + x u * yz v := by
  have hu : (u - clearX u).fst = 0 := sub_self _
  have hx : (u - clearX u).snd = u.snd := sub_zero _
  have hv : (v - clearY v).fst.fst = 0 := sub_self _
  have hy : (v - clearY v).fst.snd = v.fst.snd := sub_zero _
  change snd (snd (snd _)) = _
  rw [DualNumber.snd_mul, hu, hx, zero_mul, zero_add,
    DualNumber.snd_mul, hv, hy, mul_zero, add_zero, DualNumber.snd_mul, add_comm]
  rfl

end Triple

variable {K B : Type*} [CommRing K] [CommRing B] [Algebra ℚ B]
namespace Space
variable {S : Space K B}

/-- One coordinate test of the cycle class map. Compatibility involves
only point specializations and is independent of the chosen kernels. -/
structure Eval (S : Space K B) where
  ev : B →ₐ[ℚ] Triple
  left : ∀ u, ev (S.p u) = Triple.clearX (ev u)
  right : ∀ u, ev (S.q u) = Triple.clearY (ev u)
  last : ∀ u, ev (S.r u) = Triple.clearZ (ev u)

namespace Eval
variable (e : S.Eval)
def read : B →ₗ[ℚ] ℚ := Triple.xyz.comp e.ev.toLinearMap

theorem last_zero (u : B) : e.read (S.r u) = 0 := by
  change Triple.xyz (e.ev (S.r u)) = _
  rw [e.last, Triple.z_clear]

theorem scalar (u : B) (r : ℚ) :
    e.read (u * algebraMap ℚ B r) = r * e.read u := by
  rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul]

theorem first_xz_zero (pic : S.Picard) (y : K) : Triple.xz (e.ev (S.ch 1 y)) = 0 := by
  have h := congrArg (fun u => Triple.xz (e.ev u)) (pic.left y)
  rw [e.last, map_sub, S.fa, map_sub, e.left] at h
  change (0 : ℚ) = Triple.xz (e.ev (S.ch 1 y)) - 0 at h
  exact (h.trans (sub_zero _)).symm

theorem first_yz_zero (pic : S.Picard) (y : K) : Triple.yz (e.ev (S.ch 1 y)) = 0 := by
  have h := congrArg (fun u => Triple.yz (e.ev u)) (pic.right y)
  rw [e.last, map_sub, S.fb, map_sub, e.right] at h
  change (0 : ℚ) = Triple.yz (e.ev (S.ch 1 y)) - 0 at h
  exact (h.trans (sub_zero _)).symm

theorem product (u v : K) (n m : ℕ) :
    e.read (S.ch n (u - S.a u) * S.ch m (v - S.b v)) =
      Triple.xz (e.ev (S.ch n u)) * Triple.y (e.ev (S.ch m v)) +
      Triple.x (e.ev (S.ch n u)) * Triple.yz (e.ev (S.ch m v)) := by
  change Triple.xyz (e.ev _) = _
  rw [map_mul, map_sub, S.fa, map_sub e.ev, e.left, map_sub, S.fb, map_sub e.ev,
    e.right, Triple.mul_anchored]

end Eval
end Space
end IsoChern
