import Chapter10SelectCore
import Chapter10ResponseTwo
import Chapter10ResponseThree
import Chapter10ResponseFour

/-! The three normalized responses have unit, linear and quadratic quotients. -/

namespace StructureCompetition.Physical45.CompensationRoots.Selection
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

open Set

def two (y : ℝ) : Datum :=
  ⟨Two.alpha y, Two.lam y, Two.ell y, Two.H0 y, Two.H1 y⟩
def three (y : ℝ) : Datum :=
  ⟨Three.alpha y, Three.lam y, Three.ell y, Three.H0 y, Three.H1 y⟩
def four (y : ℝ) : Datum :=
  ⟨Four.alpha y, Four.lam y, Four.ell y, Four.H0 y, Four.H1 y⟩

theorem two_fits {y : ℝ} (hy : y ∈ Ioo lo hi) (hp : Phi y = 0) :
    Fits (two y) y (fun _ => 1) := by
  apply fit_of_certificate _ hy _ (Two.secantQuot y)
  · fun_prop
  · unfold Two.secantQuot; fun_prop
  · intro v
    simpa only [two, hp, mul_one, zero_mul, add_zero] using Two.identity y v

theorem three_fits {y : ℝ} (hy : y ∈ Ioo lo hi) (hp : Phi y = 0) :
    Fits (three y) y (fun v => v) := by
  apply fit_of_certificate _ hy _ (Three.secantQuot y)
  · fun_prop
  · unfold Three.secantQuot; fun_prop
  · intro v
    simpa only [three, hp, show v^3 = v^2*v from pow_succ v 2, zero_mul, add_zero]
      using Three.identity y v

theorem four_fits {y : ℝ} (hy : y ∈ Ioo lo hi) (hp : Phi y = 0) :
    Fits (four y) y (fun v => v^2) := by
  apply fit_of_certificate _ hy _ (Four.secantQuot y)
  · fun_prop
  · unfold Four.secantQuot; fun_prop
  · intro v
    simpa only [four, hp, show v^4 = v^2*v^2 from pow_add v 2 2, zero_mul, add_zero]
      using Four.identity y v

def weight (a b c : ℝ) := a^2*(a-b)*(a-c)
def unitQuot (a b c v : ℝ) := (v-b)*(v-c)/weight a b c

/-- The position a has unit error. The other two positions are retained. -/
def unitDatum (y a b c : ℝ) : Datum :=
  let d := weight a b c
  let z := center y
  let p := shift z (two y) z (b*c/d)
  let q := shift p (three y) z (-(b+c)/d)
  shift q (four y) z (1/d)

theorem unit_fits {y : ℝ} (hy : y ∈ Ioo lo hi) (hp : Phi y = 0) (a b c : ℝ) :
    Fits (unitDatum y a b c) y (unitQuot a b c) := by
  let d := weight a b c
  have z := center_fits hy hp
  have p := z.shifted (two_fits hy hp) z (b*c/d)
  have q := p.shifted (three_fits hy hp) z (-(b+c)/d)
  have he : unitQuot a b c =
      fun v => 0 + b*c/d*1 + -(b+c)/d*v + 1/d*v^2 := by
    funext v
    unfold unitQuot d
    ring
  rw [he]
  exact q.shifted (four_fits hy hp) z (1/d)

theorem unit_value {a b c : ℝ} (ha : a ≠ 0) (hb : a ≠ b) (hc : a ≠ c) :
    a^2*unitQuot a b c a = 1 := by
  have h : weight a b c ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ha) (sub_ne_zero.mpr hb)) (sub_ne_zero.mpr hc)
  unfold unitQuot
  rw [← mul_div_assoc, ← mul_assoc, show a^2*(a-b)*(a-c) = weight a b c from rfl, div_self h]

def signal (w d : Triple) (v : ℝ) : ℝ :=
  0 + d 0*unitQuot (w 0) (w 1) (w 2) v +
      d 1*unitQuot (w 1) (w 2) (w 0) v +
      d 2*unitQuot (w 2) (w 0) (w 1) v

def assign (y : ℝ) (w d : Triple) : Datum :=
  let z := center y
  let p := shift z (unitDatum y (w 0) (w 1) (w 2)) z (d 0)
  let q := shift p (unitDatum y (w 1) (w 2) (w 0)) z (d 1)
  shift q (unitDatum y (w 2) (w 0) (w 1)) z (d 2)

theorem assign_fits {y : ℝ} (hy : y ∈ Ioo lo hi) (hp : Phi y = 0) (w d : Triple) :
    Fits (assign y w d) y (signal w d) := by
  have z := center_fits hy hp
  have p := z.shifted (unit_fits hy hp (w 0) (w 1) (w 2)) z (d 0)
  have q := p.shifted (unit_fits hy hp (w 1) (w 2) (w 0)) z (d 1)
  exact q.shifted (unit_fits hy hp (w 2) (w 0) (w 1)) z (d 2)

structure Positions (y : ℝ) (w : Triple) : Prop where
  root : ∀ i, finiteTest y (w i)⁻¹ = 0
  nz : ∀ i, w i ≠ 0
  inj : Function.Injective w

theorem signal_value {y : ℝ} {w : Triple} (hw : Positions y w) (d : Triple) (i : Fin 3) :
    (w i)^2*signal w d (w i) = d i := by
  have value (i j k : Fin 3) (h : i ≠ j) (g : i ≠ k) :=
    unit_value (hw.nz i) (hw.inj.ne h) (hw.inj.ne g)
  have diag (i j k : Fin 3) (h : i ≠ j) (g : i ≠ k) :
      (w i)^2*(d i*unitQuot (w i) (w j) (w k) (w i)) = d i := by
    rw [mul_left_comm, value i j k h g, mul_one]
  have left (a b c : ℝ) : unitQuot a b c b = 0 := by simp [unitQuot]
  have right (a b c : ℝ) : unitQuot a b c c = 0 := by simp [unitQuot]
  fin_cases i
  · change (w 0)^2 * signal w d (w 0) = d 0
    simp [signal, left, right]
    exact diag 0 1 2 (by decide) (by decide)
  · change (w 1)^2 * signal w d (w 1) = d 1
    simp [signal, left, right]
    exact diag 1 2 0 (by decide) (by decide)
  · change (w 2)^2 * signal w d (w 2) = d 2
    simp [signal, left, right]
    exact diag 2 0 1 (by decide) (by decide)

#print axioms assign_fits
#print axioms signal_value
end
end StructureCompetition.Physical45.CompensationRoots.Selection
