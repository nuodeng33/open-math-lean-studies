module

public import RankCompetition.NR01.TransferJet
public import RankCompetition.NR01.TransferMoment

/-! Exact antiderivatives for one constant interval. Positivity of the
quadratic form follows from ordinary monotonicity of its primitive. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset
namespace RankCompetition.NR01.Transfer


def arc (x : ℝ) := x / (2 * √(1+x^2))
def arcA (x : ℝ) := 1 / (2 * (1+x^2) * √(1+x^2))
def arcB (x : ℝ) := -3*x / (2 * (1+x^2)^2 * √(1+x^2))
def arcC (x : ℝ) := (12*x^2-3) / (2 * (1+x^2)^3 * √(1+x^2))
def arcV (x : ℝ) := -x * arcA x - arc x
def arcY (x : ℝ) := -arcA x - x * arcB x

lemma sqroot_d (x : ℝ) :
    HasDerivAt (fun y : ℝ => √(1+y^2)) (x/√(1+x^2)) x := by
  have hx := hasDerivAt_id' x
  convert ((hx.pow 2).const_add 1).sqrt (by dsimp; positivity) using 1
  simp
  ring

lemma arc_d (x : ℝ) : HasDerivAt arc (arcA x) x := by
  have h : 0 < √(1+x^2) := by positivity
  have h2 := Real.sq_sqrt (by positivity : 0 ≤ 1+x^2)
  unfold arc arcA
  convert (hasDerivAt_id' x).div ((sqroot_d x).const_mul 2) (by dsimp; positivity) using 1
  field_simp
  rw [h2]
  ring

lemma arcA_d (x : ℝ) : HasDerivAt arcA (arcB x) x := by
  have h : 0 < √(1+x^2) := by positivity
  have h2 := Real.sq_sqrt (by positivity : 0 ≤ 1+x^2)
  have hk := ((hasDerivAt_id' x).pow 2).const_add 1
  unfold arcA arcB
  convert (hasDerivAt_const x (1 : ℝ)).div
    ((hk.const_mul 2).mul (sqroot_d x)) (by dsimp; positivity) using 1
  dsimp
  field_simp
  rw [h2]
  ring

lemma arcB_d (x : ℝ) : HasDerivAt arcB (arcC x) x := by
  have h : 0 < √(1+x^2) := by positivity
  have h2 := Real.sq_sqrt (by positivity : 0 ≤ 1+x^2)
  have hx := hasDerivAt_id' x
  have hk := (hx.pow 2).const_add 1
  unfold arcB arcC
  convert (hx.const_mul (-3)).div
    (((hk.pow 2).const_mul 2).mul (sqroot_d x)) (by dsimp; positivity) using 1
  dsimp
  field_simp
  rw [h2]
  ring

lemma arcV_d (x : ℝ) :
    HasDerivAt arcV (-2*arcA x-x*arcB x) x := by
  unfold arcV
  convert (((hasDerivAt_id' x).neg).mul (arcA_d x)).sub (arc_d x) using 1
  dsimp
  ring

lemma arcY_d (x : ℝ) :
    HasDerivAt arcY (-2*arcB x-x*arcC x) x := by
  unfold arcY
  convert (arcA_d x).neg.sub ((hasDerivAt_id' x).mul (arcB_d x)) using 1
  ring

lemma arcA_pos (x : ℝ) : 0 < arcA x := by
  unfold arcA
  positivity

lemma arc_strict : StrictMono arc :=
  strictMono_of_hasDerivAt_pos arc_d arcA_pos

lemma form_atom (l m n x : ℝ) :
    form l m n (arcA x) (arcB x) (-2*arcA x-x*arcB x)
      (arcC x) (-2*arcB x-x*arcC x) =
    arcA x * (l - m*3*x/(1+x^2) + n*(1-3/(1+x^2)))^2 := by
  unfold form arcA arcB arcC
  field_simp
  ring

lemma form_arc_deriv (l m n x : ℝ) :
    HasDerivAt (fun s : ℝ => form l m n (arc s) (arcA s) (arcV s) (arcB s) (arcY s))
      (arcA x * (l - m*3*x/(1+x^2) + n*(1-3/(1+x^2)))^2) x := by
  rw [← form_atom]
  let A := (((arcB_d x).add (arc_d x)).sub (arcV_d x)).const_mul (3/5)
  let B := ((arcY_d x).sub ((arcA_d x).div_const 3)).const_mul (3/5)
  let C := (((arc_d x).const_mul 2).sub (arcV_d x)).sub A
  exact ((((((arc_d x).const_mul (l^2)).add ((arcA_d x).const_mul (2*l*m))).add
    ((arcV_d x).const_mul (2*l*n))).add (A.const_mul (m^2))).add
    (B.const_mul (2*m*n))).add (C.const_mul (n^2))

lemma arc_moments {x y : ℝ} (h : y ≤ x) :
    Moments (arc x - arc y) (arcA x - arcA y) (arcV x - arcV y)
      (arcB x - arcB y) (arcY x - arcY y) := by
  intro l m n
  rw [moment_sub]
  apply sub_nonneg.mpr
  apply monotone_of_hasDerivAt_nonneg (form_arc_deriv l m n) _ h
  intro t
  exact mul_nonneg (arcA_pos t).le (sq_nonneg _)

end RankCompetition.NR01.Transfer
