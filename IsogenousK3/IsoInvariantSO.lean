import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.RowCol
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The standard representation of SO(21), with one additional fixed line. -/
namespace IsoInvariant

open Matrix

abbrev Axis := Fin 21
abbrev Label := Option Axis
abbrev V (K : Type*) := Axis → K
abbrev X (K : Type*) := K × V K
abbrev Form (K I : Type*) [Field K] := (I → X K) →ₘₗ[K] K

variable {K I : Type*} [Field K]

def unitVec (K : Type*) [Field K] (a : Axis) : V K := Pi.single a 1

def vec (K : Type*) [Field K] : Label → X K
  | none => (1, 0)
  | some a => (0, unitVec K a)

def coeff (F : Form K I) (w : I → Label) : K := F (fun i => vec K (w i))

def act (g : Matrix Axis Axis K) (x : X K) : X K := (x.1, g *ᵥ x.2)

def SOFixed (F : Form K I) : Prop :=
  ∀ g : Matrix Axis Axis K, g.det = 1 →
    (∀ x y : V K, (g *ᵥ x) ⬝ᵥ (g *ᵥ y) = x ⬝ᵥ y) →
    ∀ z : I → X K, F (fun i => act g (z i)) = F z

/-- Reflection with normal u when c times its squared length is -2. -/
def mirror (u : V K) (c : K) : Matrix Axis Axis K :=
  1 + vecMulVec u (c • u)

theorem mirror_apply (u : V K) (c : K) (v : V K) :
    mirror u c *ᵥ v = v + (c * (u ⬝ᵥ v)) • u := by
  rw [mirror, add_mulVec, one_mulVec, vecMulVec_mulVec, smul_dotProduct, smul_eq_mul]
  ext i
  simp [mul_comm]

theorem mirror_det {u : V K} {c : K} (hu : c * (u ⬝ᵥ u) = -2) :
    (mirror u c).det = -1 := by
  rw [mirror, vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow,
    smul_dotProduct, smul_eq_mul, hu]
  ring

theorem mirror_dot {u : V K} {c : K} (hu : c * (u ⬝ᵥ u) = -2) (x y : V K) :
    (mirror u c *ᵥ x) ⬝ᵥ (mirror u c *ᵥ y) = x ⬝ᵥ y := by
  rw [mirror_apply, mirror_apply, add_dotProduct, dotProduct_add, dotProduct_add]
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_comm x u]
  calc
    _ = x ⬝ᵥ y + (c * (u ⬝ᵥ u) + 2) * (c * (u ⬝ᵥ x) * (u ⬝ᵥ y)) := by ring
    _ = _ := by rw [hu]; ring

def plane (a b : Axis) (t c : K) : Matrix Axis Axis K :=
  mirror (unitVec K a - t • unitVec K b) c * mirror (unitVec K b) (-2)

theorem unit_dot (K : Type*) [Field K] (a b : Axis) :
    unitVec K a ⬝ᵥ unitVec K b = if a = b then 1 else 0 := by
  simp [unitVec, Pi.single_apply, eq_comm]

theorem plane_fixed {F : Form K I} (h : SOFixed F) {a b : Axis}
    (hab : a ≠ b) {t c : K} (hc : c * (1 + t * t) = -2) (z : I → X K) :
    F (fun i => act (plane a b t c) (z i)) = F z := by
  have hn : c * ((unitVec K a - t • unitVec K b) ⬝ᵥ
      (unitVec K a - t • unitVec K b)) = -2 := by
    simpa [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      unit_dot, hab, hab.symm] using hc
  have hb : (-2 : K) * (unitVec K b ⬝ᵥ unitVec K b) = -2 := by simp [unit_dot]
  apply h
  · rw [plane, det_mul, mirror_det hn, mirror_det hb, neg_mul_neg, one_mul]
  intro x y
  rw [plane, ← mulVec_mulVec, ← mulVec_mulVec, mirror_dot hn, mirror_dot hb]

theorem plane_axis {a b : Axis} (hab : a ≠ b) (t c : K) :
    plane a b t c *ᵥ unitVec K a =
      (1 + c) • unitVec K a + (-(c * t)) • unitVec K b := by
  rw [plane, ← mulVec_mulVec, mirror_apply (unitVec K b), unit_dot,
    ite_eq_right hab.symm, mul_zero, zero_smul, add_zero, mirror_apply, sub_dotProduct,
    smul_dotProduct, unit_dot, unit_dot, ite_eq_left rfl, ite_eq_right hab.symm]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

theorem plane_other {a b j : Axis} (ha : j ≠ a) (hb : j ≠ b) (t c : K) :
    plane a b t c *ᵥ unitVec K j = unitVec K j := by
  rw [plane, ← mulVec_mulVec, mirror_apply (unitVec K b), unit_dot,
    ite_eq_right hb.symm, mul_zero, zero_smul, add_zero, mirror_apply, sub_dotProduct,
    smul_dotProduct, unit_dot, unit_dot, ite_eq_right ha.symm, ite_eq_right hb.symm]
  simp

theorem quarter_axis_right (K : Type*) [Field K] {a b : Axis} (hab : a ≠ b) :
    plane a b (1 : K) (-1) *ᵥ unitVec K b = -unitVec K a := by
  have hb : mirror (unitVec K b) (-2) *ᵥ unitVec K b = -unitVec K b := by
    rw [mirror_apply, unit_dot, ite_eq_left rfl]
    ext i
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [plane, ← mulVec_mulVec, hb, mulVec_neg, mirror_apply, sub_dotProduct,
    smul_dotProduct, unit_dot, unit_dot, ite_eq_right hab, ite_eq_left rfl]
  ext i
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

theorem quarter_word (K : Type*) [Field K] {a b : Axis} (hab : a ≠ b) (l : Label) :
    act (plane a b (1 : K) (-1)) (vec K l) =
      (if l = some b then (-1 : K) else 1) • vec K (l.map (Equiv.swap a b)) := by
  cases l with
  | none => simp [act, vec]
  | some j =>
    by_cases he : j = a
    · subst j
      simp [act, vec, hab, plane_axis hab]
    by_cases hf : j = b
    · subst j
      simp [act, vec, quarter_axis_right K hab]
    simp [act, vec, hf, plane_other he hf, Equiv.swap_apply_of_ne_of_ne he hf]

variable [CharZero K]

theorem spread_fixed {F : Form K I} (h : SOFixed F) {a b : Axis}
    (hab : a ≠ b) (z : I → X K) :
    F (fun i => act (plane a b (2 : K) (-2 / 5)) (z i)) = F z :=
  plane_fixed h hab (by norm_num) z

theorem spread_axis (K : Type*) [Field K] [CharZero K] {a b : Axis} (hab : a ≠ b) :
    act (plane a b (2 : K) (-2 / 5)) (vec K (some a)) =
      (4 / 5 : K) • vec K (some b) + (3 / 5 : K) • vec K (some a) := by
  simp only [act, vec, plane_axis hab]
  have hc : (1 : K) + -2 / 5 = 3 / 5 := by norm_num
  have hs : -((-2 : K) / 5 * 2) = 4 / 5 := by ring
  rw [hc, hs, add_comm]
  simp

omit [CharZero K] in
theorem spread_other {a b : Axis} {l : Label} (ha : l ≠ some a) (hb : l ≠ some b) :
    act (plane a b (2 : K) (-2 / 5)) (vec K l) = vec K l := by
  cases l with
  | none => simp [act, vec]
  | some j =>
    have hj : j ≠ a := fun h => ha (congrArg some h)
    have hk : j ≠ b := fun h => hb (congrArg some h)
    simp [act, vec, plane_other hj hk]

end IsoInvariant
