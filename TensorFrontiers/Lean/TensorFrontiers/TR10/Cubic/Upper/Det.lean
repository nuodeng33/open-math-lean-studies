module

public import TensorFrontiers.TR10.Cubic.Upper.Frame

/-! Alternation of the local triple moment by cancellation on each edge star. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Upper

abbrev Vec := Fin 3 → ℂ

def vol (x y z : Vec) : ℂ :=
  x 0 * y 1 * z 2 + x 1 * y 2 * z 0 + x 2 * y 0 * z 1 -
  x 0 * y 2 * z 1 - x 2 * y 1 * z 0 - x 1 * y 0 * z 2

def eval (x y : Vec) : ℂ := ∑ i, x i * y i

def basis : Fin 3 → Vec := fun i j => if i = j then 1 else 0

@[simp] theorem basis_eval (i : Fin 3) (v : Vec) : eval (basis i) v = v i := by
  simp [eval,basis]

variable {κ : Type} [Fintype κ] (c : κ → ℂ) (U V W : κ → Vec)

def moment (x y z : Vec) : ℂ :=
  ∑ t, c t * eval x (U t) * eval y (V t) * eval z (W t)

def detSum : ℂ := ∑ t, c t * vol (U t) (V t) (W t)

theorem moment₁₂ (x y z : Vec) : moment c U V W x y z = moment c V U W y x z := by
  apply Finset.sum_congr rfl
  intro t _
  ring

theorem moment₂₃ (x y z : Vec) : moment c U V W x y z = moment c U W V x z y := by
  apply Finset.sum_congr rfl
  intro t _
  ring

theorem eval_add (x y v : Vec) : eval (x+y) v = eval x v + eval y v := by
  simp [eval, add_mul, Finset.sum_add_distrib]

structure Alternates : Prop where
  first : ∀ x z, moment c U V W x x z = 0
  last : ∀ x y, moment c U V W x y y = 0

variable {c U V W}

theorem Alternates.swap₁ (h : Alternates c U V W) (x y z : Vec) :
    moment c U V W x y z = -moment c U V W y x z := by
  rw [eq_neg_iff_add_eq_zero]
  have hxy : moment c U V W (x+y) (x+y) z =
      moment c U V W x x z + moment c U V W y y z +
      (moment c U V W x y z + moment c U V W y x z) := by
    unfold moment
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    rw [eval_add, eval_add]
    ring
  simpa [h.first] using hxy.symm

theorem Alternates.swap₂ (h : Alternates c U V W) (x y z : Vec) :
    moment c U V W x y z = -moment c U V W x z y := by
  rw [eq_neg_iff_add_eq_zero]
  have hyz : moment c U V W x (y+z) (y+z) =
      moment c U V W x y y + moment c U V W x z z +
      (moment c U V W x y z + moment c U V W x z y) := by
    unfold moment
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    rw [eval_add, eval_add]
    ring
  simpa [h.last] using hyz.symm

theorem Alternates.coeff (h : Alternates c U V W) (i j k : Fin 3) :
    moment c U V W (basis i) (basis j) (basis k) =
    vol (basis i) (basis j) (basis k) *
      moment c U V W (basis 0) (basis 1) (basis 2) := by
  have hf (x y : Vec) : moment c U V W x y x = 0 := by rw [h.swap₁, h.last, neg_zero]
  have h₁ := h.swap₁ (basis 1) (basis 0) (basis 2)
  have h₂ := h.swap₂ (basis 0) (basis 2) (basis 1)
  have h₃ := h.swap₂ (basis 1) (basis 2) (basis 0)
  have h₄ := h.swap₁ (basis 2) (basis 0) (basis 1)
  have h₅ := h.swap₂ (basis 2) (basis 1) (basis 0)
  have hb (r s : Fin 3) : basis r s = if r = s then 1 else 0 := rfl
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [vol, hb, h.first, h.last, hf]
  all_goals grind


theorem moment_expand (x y z : Vec) :
    moment c U V W x y z =
      ∑ i, ∑ j, ∑ k, x i * y j * z k * moment c U V W (basis i) (basis j) (basis k) := by
  unfold moment
  simp only [basis_eval, Finset.mul_sum]
  calc
    _ = ∑ t, ∑ i, ∑ j, ∑ k, x i * y j * z k * (c t * U t i * V t j * W t k) := by
      apply Finset.sum_congr rfl
      intro t _
      unfold eval
      rw [Finset.mul_sum (a := c t), Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum (a := c t * (x i * U t i)), Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]

theorem Alternates.moment_eq (h : Alternates c U V W) (x y z : Vec) :
    moment c U V W x y z = vol x y z * moment c U V W (basis 0) (basis 1) (basis 2) := by
  rw [moment_expand]
  generalize hm : moment c U V W (basis 0) (basis 1) (basis 2) = M
  have hb (i j k : Fin 3) : moment c U V W (basis i) (basis j) (basis k) =
      vol (basis i) (basis j) (basis k) * M := by rw [← hm]; exact h.coeff i j k
  simp only [Fin.sum_univ_three, hb]
  norm_num [vol,basis]
  ring

theorem Alternates.det_eq (h : Alternates c U V W) :
    detSum c U V W = 6 * moment c U V W (basis 0) (basis 1) (basis 2) := by
  let m (i j k : Fin 3) := moment c U V W (basis i) (basis j) (basis k)
  have he : detSum c U V W =
      m 0 1 2 + m 1 2 0 + m 2 0 1 - m 0 2 1 - m 2 1 0 - m 1 0 2 := by
    unfold detSum m moment
    simp only [basis_eval, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro t _
    unfold vol
    ring
  rw [he]
  unfold m
  rw [h.coeff 1 2 0,h.coeff 2 0 1,h.coeff 0 2 1,h.coeff 2 1 0,h.coeff 1 0 2]
  norm_num [vol,basis]
  ring

theorem Alternates.identity (h : Alternates c U V W) (x y z : Vec) :
    6 * moment c U V W x y z = vol x y z * detSum c U V W := by
  rw [h.moment_eq, h.det_eq]
  ring

end TensorFrontiers.TR10.Cubic.Upper
