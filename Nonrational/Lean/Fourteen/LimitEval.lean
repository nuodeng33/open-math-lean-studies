module

public import Fourteen.LimitData
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Evaluation of the integer coefficient certificate at a real parameter. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace Fourteen.LimitFamily

def quad (u : ℝ) (z : Quad) : ℝ :=
  z.1 + (z.2.1 * u +
    z.2.2 * u ^ 2)

def quart (u : ℝ) (z : Quart) : ℝ :=
  z.1 + (z.2.1 * u +
    z.2.2.1 * u ^ 2 +
    z.2.2.2.1 * u ^ 3 +
    z.2.2.2.2 * u ^ 4)

def sext (u : ℝ) (z : Sext) : ℝ :=
  z.1 + (z.2.1 * u +
    z.2.2.1 * u ^ 2 +
    z.2.2.2.1 * u ^ 3 +
    z.2.2.2.2.1 * u ^ 4 +
    z.2.2.2.2.2.1 * u ^ 5 +
    z.2.2.2.2.2.2 * u ^ 6)

private lemma eval_add (u : ℝ) (x y : Sext) :
    sext u (add x y) = sext u x + sext u y := by
  simp only [sext, add, Int.cast_add]
  ring

private lemma eval_mul (u : ℝ) (x : Quart) (y : Quad) :
    sext u (mul x y) = quart u x * quad u y := by
  simp only [sext, mul, quad, quart, Int.cast_add, Int.cast_mul]
  ring

private lemma eval_positive {u : ℝ} (hu : 0 ≤ u) (z : Sext) (hz : positive z) :
    1 ≤ sext u z := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := hz
  have h0' : 1 ≤ (z.1 : ℝ) := by
    exact_mod_cast (show (1 : ℤ) ≤ z.1 from h0)
  have h1' : 0 < (z.2.1 : ℝ) := by exact_mod_cast h1
  have h2' : 0 < (z.2.2.1 : ℝ) := by exact_mod_cast h2
  have h3' : 0 < (z.2.2.2.1 : ℝ) := by exact_mod_cast h3
  have h4' : 0 < (z.2.2.2.2.1 : ℝ) := by exact_mod_cast h4
  have h5' : 0 < (z.2.2.2.2.2.1 : ℝ) := by exact_mod_cast h5
  have h6' : 0 < (z.2.2.2.2.2.2 : ℝ) := by exact_mod_cast h6
  exact h0'.trans (le_add_of_nonneg_right (by positivity))

def asForm (v : Vec) : Form where
  toFun p := v 0 * p 0 + v 1 * p 1 + v 2 * p 2 + v 3 * p 3 + v 4 * p 4
  map_add' p q := by simp only [Pi.add_apply]; ring
  map_smul' a p := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

namespace Table

variable {m n : ℕ} (d : Table m n)

def point (u : ℝ) (i : Fin n) : Vec := fun k ↦ quad u (d.points i k)

def normal (u : ℝ) (f : Fin m) : Vec := fun k ↦ quart u (d.forms f k)

def slack (u : ℝ) (f : Fin m) (i : Fin n) : ℝ :=
  asForm (d.normal u f) (d.point u i)

lemma eval (u : ℝ) (f : Fin m) (i : Fin n) :
    d.slack u f i = sext u (pairing (d.forms f) (d.points i)) := by
  simp only [pairing, eval_add, eval_mul]
  rfl

variable {d : Table m n}

/-- Every unchanged entry either vanishes or is bounded below by one. -/
lemma regular (hd : d.Verified) {u : ℝ} (hu : 0 ≤ u) (f : Fin m) (i : Fin n)
    (hfi : ¬ (f = d.row ∧ i = d.col)) :
    if d.mask f i then d.slack u f i = 0 else 1 ≤ d.slack u f i := by
  let instPos (z : Sext) : Decidable (positive z) := by unfold positive; infer_instance
  have h := hd.1 f i
  unfold good at h
  dsimp only at h
  rw [ite_eq_right hfi] at h
  rw [eval]
  split <;> rename_i hf
  · rw [ite_eq_left hf, decide_eq_true_eq] at h
    rw [h]
    simp [sext]
  · rw [ite_eq_right hf, decide_eq_true_eq] at h
    exact eval_positive hu _ h

lemma exceptional (hd : d.Verified) (u : ℝ) :
    d.slack u d.row d.col = quart u d.weight * (16 + 16 * u - u ^ 2) := by
  have h := hd.1 d.row d.col
  unfold good at h
  dsimp only at h
  rw [ite_eq_left (And.intro rfl rfl), decide_eq_true_eq] at h
  rw [eval, h, eval_mul]
  congr 1
  norm_num [quad]
  ring

lemma weight_pos (hd : d.Verified) {u : ℝ} (hu : 0 ≤ u) :
    0 < quart u d.weight := by
  obtain ⟨_, _, h0, h1, h2, h3, h4⟩ := hd
  unfold quart
  positivity

end Table
end Fourteen.LimitFamily
