module

public import Fourteen.Basic
public import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact arithmetic for homogeneous models over the golden field

The tabulated pairs represent a + b t, where t is the positive root of t² + t = 1.
The first coordinate is the affine denominator. Starting from the projective coordinates
(q₁,q₂,q₃,u,v) in the independent determinant check, use the change of coordinates
((1+t)(q₁+q₂+q₃)+u+v,q₁,q₂,q₃,u) and positive rescalings of the rows.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace Fourteen
namespace Construction

abbrev Coeff := ℤ × ℤ

def plus (x y : Coeff) : Coeff := (x.1 + y.1, x.2 + y.2)

def times (x y : Coeff) : Coeff :=
  (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

def pairing (x y : Fin 5 → Coeff) : Coeff :=
  plus (plus (plus (plus (times (x 0) (y 0)) (times (x 1) (y 1)))
    (times (x 2) (y 2))) (times (x 3) (y 3))) (times (x 4) (y 4))

/-- Test strict positivity at both endpoints of the interval [3/5, 5/8]. -/
def pos (x : Coeff) : Bool :=
  decide (0 < 5 * x.1 + 3 * x.2) && decide (0 < 8 * x.1 + 5 * x.2)

def t : ℝ := (Real.sqrt 5 - 1) / 2

private lemma quadratic : t * t = 1 - t := by
  unfold t
  nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]

private lemma bounds : 3 ≤ 5 * t ∧ 8 * t ≤ 5 := by
  unfold t
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have h' := Real.sqrt_nonneg 5
  constructor <;> nlinarith

def value (x : Coeff) : ℝ := x.1 + x.2 * t

private lemma positive {x : Coeff} (h : pos x = true) : 0 < value x := by
  simp only [pos, Bool.and_eq_true, decide_eq_true_eq] at h
  have h₁ : 0 < 5 * (x.1 : ℝ) + 3 * (x.2 : ℝ) := by exact_mod_cast h.1
  have h₂ : 0 < 8 * (x.1 : ℝ) + 5 * (x.2 : ℝ) := by exact_mod_cast h.2
  unfold value
  rcases le_total 0 (x.2 : ℝ) with hs | hs
  · linarith only [h₁, mul_le_mul_of_nonneg_right bounds.1 hs]
  · linarith only [h₂, mul_le_mul_of_nonpos_right bounds.2 hs]

private lemma value_plus (x y : Coeff) : value (plus x y) = value x + value y := by
  simp only [value, plus, Int.cast_add]
  ring

private lemma value_times (x y : Coeff) : value (times x y) = value x * value y := by
  simp only [value, times, Int.cast_add, Int.cast_sub, Int.cast_mul]
  linarith only [congrArg (fun a : ℝ => (x.2 : ℝ) * (y.2 : ℝ) * a) quadratic]

lemma two_mem (K : Subfield ℝ) : (2 : ℝ) ∈ K := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num]
  exact K.add_mem K.one_mem K.one_mem

theorem value_mem {K : Subfield ℝ} (h : Real.sqrt 5 ∈ K) (x : Coeff) : value x ∈ K :=
  K.add_mem (K.intCast_mem _) (K.mul_mem (K.intCast_mem _)
    (K.div_mem (K.sub_mem h K.one_mem) (two_mem K)))

variable {n m : ℕ} (rays : Fin n → Fin 5 → Coeff) (normals : Fin m → Fin 5 → Coeff)

def point (i : Fin n) : Point :=
  fun k => value (rays i k.succ) / value (rays i 0)

def form (f : Fin m) : Form where
  toFun p := value (normals f 0) * p 0 + value (normals f 1) * p 1 +
    value (normals f 2) * p 2 + value (normals f 3) * p 3 + value (normals f 4) * p 4
  map_add' p q := by simp only [Pi.add_apply]; ring
  map_smul' a p := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem eval (denominators : ∀ i, pos (rays i 0) = true) (f : Fin m) (i : Fin n) :
    form normals f (hom (point rays i)) = value (pairing (normals f) (rays i)) / value (rays i 0) := by
  have h : hom (point rays i) = fun k => value (rays i k) / value (rays i 0) := by
    funext k
    refine Fin.cases ?_ (fun _ => rfl) k
    exact (div_self (positive (denominators i)).ne').symm
  rw [h]
  simp only [form, LinearMap.coe_mk, AddHom.coe_mk, pairing, value_plus, value_times,
    ← mul_div_assoc, ← add_div]


def good (onFace : Fin m → Fin n → Bool) (f : Fin m) (i : Fin n) : Bool :=
  let z := pairing (normals f) (rays i)
  if onFace f i then decide (z = (0,0)) else pos z

theorem checked (onFace : Fin m → Fin n → Bool)
    (denominators : ∀ i, pos (rays i 0) = true)
    (certified : ∀ f i, good rays normals onFace f i = true) (f : Fin m) (i : Fin n) :
    if onFace f i then form normals f (hom (point rays i)) = 0
    else 0 < form normals f (hom (point rays i)) := by
  have h := certified f i
  unfold good at h
  dsimp only at h
  rw [eval rays normals denominators]
  split <;> rename_i hfi
  · rw [ite_eq_left hfi, decide_eq_true_eq] at h
    rw [h]
    simp [value]
  · rw [ite_eq_right hfi] at h
    exact div_pos (positive h) (positive (denominators i))

theorem coord_mem {K : Subfield ℝ} (hk : Real.sqrt 5 ∈ K) (i : Fin n) (k : Fin 4) :
    point rays i k ∈ K :=
  K.div_mem (value_mem hk _) (value_mem hk _)

theorem eval_mem (denominators : ∀ i, pos (rays i 0) = true)
    (K : Subfield ℝ) (hk : Real.sqrt 5 ∈ K) (f i) :
    form normals f (hom (point rays i)) ∈ K := by
  rw [eval rays normals denominators]
  exact K.div_mem (value_mem hk _) (value_mem hk _)

end Construction
end Fourteen
