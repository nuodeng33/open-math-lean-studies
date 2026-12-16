import O4V2CapSlice
import O4V2PencilRow

/-! # Single three-variable certificate interface, q = 1/4
All moment identities below include atoms at zero. The hinge expression is
valid even when some corner vanishes, and the gain certificate never divides
by a moment (which can vanish). -/
open MeasureTheory Set
open scoped BigOperators Classical
namespace MAIS.O4.V2.Slice
noncomputable section
open SparseUniform O4FirstCap Rank Endpoint

/-- Signed partner slopes; the two other atoms are not reflected. -/
def vertex (p : ℕ) (u v z : ℝ) :=
    9/16 * relu z ^ p +
    3/16 * ((relu (z+u)^(p+1)-relu z^(p+1))/(((p:ℝ)+1)*u)
            + (relu (z+v)^(p+1)-relu z^(p+1))/(((p:ℝ)+1)*v)) +
    1/16 * (relu (z+u+v)^(p+2)-relu (z+u)^(p+2)-relu (z+v)^(p+2)+relu z^(p+2)) /
      (((p:ℝ)+1)*((p:ℝ)+2)*u*v)

def sqScore (u v z : ℝ) :=
    3/4 * vertex 2 u v z + (vertex 3 u v (1+z) - vertex 3 u v z) / 12

def crossScore (u v z : ℝ) :=
    vertex 2 u v (1+z) / 8 - (vertex 3 u v (1+z) - vertex 3 u v z) / 24

private theorem last {p : ℕ} (hp : 0 < p) {g : ℝ} (hg : g ≠ 0) (d : ℝ) :
    moment (3/4) p (fun _ : Fin 1 => g) d =
      3/4 * relu d ^ p + (1/4) * ((relu (g+d)^(p+1) - relu d^(p+1))/(((p:ℝ)+1)*g)) := by
  have hs : 0 ≤ (3:ℝ)/4 := by norm_num
  have ht : (3:ℝ)/4 ≤ 1 := by norm_num
  rw [moment_step hs ht hp _ _ 0]
  simp only [hg,if_false,moment_zero hs ht]
  ring

set_option maxHeartbeats 1200000 in
theorem vertex_correct {p : ℕ} (hp : 0 < p) {u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (z : ℝ) :
    moment (3/4) p ![u,v] z = vertex p u v z := by
  have hs : 0 ≤ (3:ℝ)/4 := by norm_num
  have ht : (3:ℝ)/4 ≤ 1 := by norm_num
  have he : ![u,v] ∘ (0 : Fin 2).succAbove = fun _ => v := by
    funext i; fin_cases i; rfl
  rw [moment_step hs ht hp _ _ 0]
  simp only [Matrix.cons_val_zero,hu,if_false,he,last hp hv,last (Nat.succ_pos _) hv,
    Nat.cast_succ]
  rw [add_assoc (p:ℝ),one_add_one_eq_two,add_comm u z,add_comm v z,
    add_comm v (z+u)]
  unfold vertex
  field_simp
  ring

private theorem homogeneous {a : ℝ} (ha : 0 ≤ a) (u v z : ℝ) (p : ℕ) :
    moment (3/4) p ![a*u,a*v] (a*z) = a^p * moment (3/4) p ![u,v] z := by
  unfold moment
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [show affineRow ![a*u,a*v] (a*z) x = a * affineRow ![u,v] z x by
        simp [affineRow,Fin.sum_univ_two];ring]
  rw [show ∀ t : ℝ, relu (a*t) = a*relu t from fun t => by
        unfold relu
        rw [mul_max_of_nonneg _ _ ha,mul_zero],mul_pow]

set_option maxHeartbeats 1200000 in
theorem row_exact {u v a : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (ha : 0 < a) (z : ℝ) :
    L (1/4) a (a*u) (a*v) (a*z) =
      1/12 + a^2 * sqScore u v z - 2*a * crossScore u v z := by
  have hs : 0 ≤ (3:ℝ)/4 := by norm_num
  have ht : (3:ℝ)/4 ≤ 1 := by norm_num
  have he : ![a,a*u,a*v] ∘ (0 : Fin 3).succAbove = ![a*u,a*v] := by
    funext i; fin_cases i <;> rfl
  rw [Pencil.eqL,err_exact hs ht,moment_step hs ht (by decide : 0 < 2) _ _ 0,mixed_step hs ht]
  simp only [Matrix.cons_val_zero,he,ha.ne',if_false,
    show a+a*z = a*(1+z) by ring,homogeneous ha.le,
    vertex_correct (by decide : 0 < 2) hu hv, vertex_correct (by decide : 0 < 3) hu hv]
  unfold sqScore crossScore
  norm_num
  field_simp
  ring

def Tgt (A κ u v : ℝ) := A + κ * (pot u + pot v)

/-- This is the remaining single bounded inequality, not an axiom. -/
def Margin (A κ : ℝ) : Prop :=
  ∀ (u v z : ℝ), |u| ∈ Icc (17/100:ℝ) (29/20) →
    |v| ∈ Icc (17/100:ℝ) (29/20) → z ∈ Icc (-4:ℝ) 4 →
    (crossScore u v z)^2 ≤ Tgt A κ u v * sqScore u v z

theorem pay_square {a T C H : ℝ} (hp : 0 < T) (hc : C^2 ≤ T*H) :
    1/12 - T ≤ 1/12 + a^2*H - 2*a*C := by
  apply le_of_mul_le_mul_left _ hp
  linarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg a),sq_nonneg (a*C-T)]

private theorem outer {a u v z : ℝ} (ha : 2/5 < a)
    (hu : |u| ≤ 29/20) (hv : |v| ≤ 29/20) (hz : z ∉ Icc (-4:ℝ) 4) :
    1/43 ≤ L (1/4) a (a*u) (a*v) (a*z) := by
  have ha' : 0 < a := by linarith
  letI := coordinateLaw_probability (s:=1-1/4) (by norm_num) (by norm_num)
  have ht : (1:ℝ)/43 = ∫ _ : ℝ, (1:ℝ)/43 ∂coordinateLaw (1-1/4) := by
    rw [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
  refine ht.trans_le (integral_mono_ae (integrable_const _) (coordinate_integrable _ (by fun_prop)) ?_)
  filter_upwards [coordinateLaw_ae_unit (1-1/4)] with w hw
  refine ht.trans_le (integral_mono_ae (integrable_const _) (coordinate_integrable _ (by fun_prop)) ?_)
  filter_upwards [coordinateLaw_ae_unit (1-1/4)] with y hy
  have ht1 : |u*y| ≤ 29/20 := by
    rw [abs_mul,abs_of_nonneg hy.1]
    exact (mul_le_of_le_one_right (abs_nonneg u) hy.2).trans hu
  have ht2 : |v*w| ≤ 29/20 := by
    rw [abs_mul,abs_of_nonneg hw.1]
    exact (mul_le_of_le_one_right (abs_nonneg v) hw.2).trans hv
  rw [abs_le] at ht1 ht2
  let d := a*u*y+(a*v*w+a*z)
  change 1/43 ≤ R (1/4) a d
  rcases not_and_or.mp hz with hl|hr
  · have h0 : a+d ≤ 0 := by
      unfold d
      linarith only [mul_nonpos_of_nonneg_of_nonpos ha'.le
        (show 1+u*y+v*w+z ≤ 0 by linarith only [not_le.mp hl,ht1.2,ht2.2])]
    have he : U a d = 1/3 := by
      have heq : U a d = ∫ x, x^2 ∂coordinateLaw 0 := by
        apply integral_congr_ae
        filter_upwards [coordinateLaw_ae_unit 0] with x hx
        rw [relu,max_eq_left (by linarith [mul_le_of_le_one_right ha'.le hx.2] : a*x+d ≤ 0),sub_zero]
      rw [heq,Upow]
      norm_num
    rw [R,he]
    linarith only [sq_nonneg (relu d)]
  · have h0 : 2/5 ≤ d := by
      unfold d
      linarith only [ha,mul_le_mul_of_nonneg_left
        (show 1 ≤ u*y+v*w+z by linarith only [not_le.mp hr,ht1.1,ht2.1]) ha'.le]
    rw [R,relu,max_eq_right (by linarith : 0 ≤ d)]
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2/5) h0 2,U_nonneg a d]

theorem margin_to_row {A κ : ℝ} (hp : 1/16 ≤ A+2*κ) (hk : κ ≤ 0)
    (hm : Margin A κ) : RowBound A κ := by
  intro u v z a hu hv ha _
  have hb (x : ℝ) : pot x ≤ 1 := by
    unfold pot
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have ht : 1/16 ≤ Tgt A κ u v := by
    unfold Tgt
    linarith only [hp,mul_le_mul_of_nonpos_left (add_le_add (hb u) (hb v)) hk]
  change 1/12 - Tgt A κ u v ≤ _
  by_cases hz : z ∈ Icc (-4:ℝ) 4
  · have hn {x : ℝ} (hx : 17/100 ≤ |x|) : x ≠ 0 := by
      rintro rfl; norm_num at hx
    rw [row_exact (hn hu.1) (hn hv.1) (by linarith : 0 < a)]
    exact pay_square (by linarith) (hm u v z hu hv hz)
  exact (show 1/12 - Tgt A κ u v ≤ 1/43 by linarith).trans (outer ha hu.2 hv.2 hz)

#print axioms vertex_correct
#print axioms row_exact
#print axioms margin_to_row
end
end MAIS.O4.V2.Slice

