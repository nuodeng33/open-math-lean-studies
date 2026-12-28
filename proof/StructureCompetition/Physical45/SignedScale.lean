module

public import StructureCompetition.Physical45.JointLimit
public import StructureCompetition.IsolatedGaps.Dilation

/-! NIL-PHYSICAL-44. A signed scale and a continuous extension of every normalized scaled coefficient. -/
@[expose] public section
namespace StructureCompetition.Physical45
open Polynomial IsolatedGaps Topology Filter
open scoped Polynomial
noncomputable section

namespace Center
variable (y : Center) {P : Ambient} {r : ℝ}

def scale (P : Ambient) (r : ℝ) := root3 (r*y.direction P 9/4)

lemma scale_cube (P : Ambient) (r : ℝ) : y.scale P r ^ 3 = r*y.direction P 9/4 :=
  cube_root3 _

lemma scale_zero (P : Ambient) : y.scale P 0 = 0 := by
  have h := root3_cube 0
  simpa [scale] using (show root3 ((0:ℝ)^3) = 0 from h)

lemma scale_ne (hp : y.direction P 9 ≠ 0) (hr : r ≠ 0) : y.scale P r ≠ 0 :=
  root3_ne (div_ne_zero (mul_ne_zero hr hp) (by norm_num))

lemma scale_continuous : Continuous (fun z : Data => y.scale z.1 z.2) :=
  root3_continuous.comp ((continuous_snd.mul
    ((continuous_apply 9).comp (y.direction_continuous.comp continuous_fst))).div_const _)

def weight (P : Ambient) (r : ℝ) (j : ℕ) :=
  (4 * entry y.a y.b y.c j (y.change P r) / y.direction P 9) *
    y.scale P r ^ (3 - j%4)

theorem weight_continuous (hp : y.direction P 9 ≠ 0) (j : ℕ) :
    ContinuousAt (fun z : Data => y.weight z.1 z.2 j) (P,0) := by
  have hd : ContinuousAt (fun z : Data => y.direction z.1 9) (P,0) :=
    (continuous_apply 9).continuousAt.comp (y.direction_continuous.continuousAt.comp continuousAt_fst)
  exact ((continuousAt_const.mul (y.change_continuous P (entry y.a y.b y.c j))).div hd hp).mul
    (y.scale_continuous.continuousAt.pow _)

theorem weight_eq (hp : y.direction P 9 ≠ 0) (hr : r ≠ 0) (hl : lead P r ≠ 0) (j : ℕ) :
    entry y.a y.b y.c j (y.normalize P r-y.origin) / y.scale P r ^ (j % 4) =
      y.weight P r j := by
  rw [y.change_exact P r hl,add_sub_cancel_left,map_smul,smul_eq_mul,weight]
  apply (div_eq_iff (pow_ne_zero _ (y.scale_ne hp hr))).mpr
  rw [mul_assoc _ (_ ^ _) (_ ^ _),← pow_add,Nat.sub_add_cancel (by omega),scale_cube]
  field_simp

end Center

end
end StructureCompetition.Physical45
