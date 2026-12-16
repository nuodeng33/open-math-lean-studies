import O4V2CapBridge
/-! # Both exterior chambers, with exact agreement at every hinge
The scalar certificate may omit silent and affine extremes. The lower
extreme uses a shifted-square inequality, the upper one a completed
regression square. Neither needs a floating-point bound. -/
open MeasureTheory Set
open scoped BigOperators Classical
namespace MAIS.O4.V2.Slice
noncomputable section
open SparseUniform O4FirstCap Rank Endpoint

def Coeff (A κ : ℝ) := 189/2500 ≤ A ∧ -(4/625) ≤ κ ∧ κ ≤ -(63/10000)
def Aff (u v z : ℝ) := 0 ≤ z ∧ 0 ≤ z+u ∧ 0 ≤ z+v ∧ 0 ≤ z+u+v

variable {u v z A κ : ℝ}

theorem uniform_floor (h : Coeff A κ) : 1/16 ≤ Tgt A κ u v := by
  have hb (x : ℝ) : pot x ≤ 1 := by
    unfold pot
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hk : κ ≤ 0 := by linarith only [h.2.2]
  unfold Tgt
  linarith only [h.1,h.2.1,mul_le_mul_of_nonpos_left (add_le_add (hb u) (hb v)) hk]

theorem affine_floor (h : Coeff A κ) : 1/64 + (13/192)/(1+(u^2+v^2)) ≤ Tgt A κ u v := by
  let w := u^2+v^2
  have hn : 0 ≤ w := by unfold w; positivity
  have hw : 0 < 1+w := by positivity
  apply (le_sub_iff_add_le').mp
  apply (div_le_iff₀ hw).mpr
  rcases le_total (1/2) w with he|he
  · have ht := uniform_floor (u:=u) (v:=v) h
    nlinarith only [show (1/2:ℝ) ≤ u^2+v^2 from he,ht,
      mul_le_mul_of_nonneg_right (sub_le_sub_right ht (1/64)) hw.le]
  have hb (x : ℝ) : pot x ≤ 8*x^2-1 := by
    unfold pot
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [sq_nonneg (x^2)]
  have hk : κ ≤ 0 := by linarith only [h.2.2]
  have ht : 441/5000-32/625*w ≤ Tgt A κ u v := by
    have hm := mul_le_mul_of_nonpos_left (add_le_add (hb u) (hb v)) hk
    unfold Tgt
    unfold w at *
    linarith only [hm,h.1,h.2.2,mul_le_mul_of_nonneg_right h.2.1 hn]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (sub_le_sub_right ht (1/64)) hw.le)
  nlinarith only [mul_nonneg hn (sub_nonneg.mpr he),hn,he]

private theorem affine_vertex2 (hu : u ≠ 0) (hv : v ≠ 0) (h : Aff u v z) :
    vertex 2 u v z = (z+(u+v)/8)^2+13/192*(u^2+v^2) := by
  unfold vertex relu
  rw [max_eq_right h.1,max_eq_right h.2.1,max_eq_right h.2.2.1,max_eq_right h.2.2.2]
  norm_num
  field_simp
  ring

set_option maxHeartbeats 1200000 in
private theorem affine_vertex3 (hu : u ≠ 0) (hv : v ≠ 0) (h : Aff u v z) :
    vertex 3 u v z = (z+(u+v)/8)^3+13/64*(z+(u+v)/8)*(u^2+v^2)+9/256*(u^3+v^3) := by
  unfold vertex relu
  rw [max_eq_right h.1,max_eq_right h.2.1,max_eq_right h.2.2.1,max_eq_right h.2.2.2]
  norm_num
  field_simp
  ring

theorem affine (hc : Coeff A κ) (hu : u ≠ 0) (hv : v ≠ 0) (h : Aff u v z) :
    (crossScore u v z)^2 ≤ Tgt A κ u v * sqScore u v z := by
  have h' : Aff u v (1+z) := by
    obtain ⟨h0,h1,h2,h3⟩ := h
    unfold Aff
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  let r := 1 + (u^2 + v^2)
  let m := z + (u+v+1)/8
  have hp : 0 < r := by unfold r; positivity
  have hs : sqScore u v z = m^2 + 13/192*r := by
    rw [sqScore,affine_vertex2 hu hv h,affine_vertex3 hu hv h',affine_vertex3 hu hv h]
    unfold m r
    ring
  have ht : crossScore u v z = m/8 + 13/192 := by
    rw [crossScore,affine_vertex2 hu hv h',affine_vertex3 hu hv h',affine_vertex3 hu hv h]
    unfold m
    ring
  rw [ht,hs]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (affine_floor hc) (by positivity))
  have ee : (1/64 + (13/192)/r)*(m^2 + 13/192*r) - (m/8 + 13/192)^2 =
      (13/192)/r * (m-r/8)^2 := by field_simp;ring
  apply sub_nonneg.mp
  rw [ee]
  positivity

private theorem silent_factor (u y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
    u*y ≤ relu u := by
  rcases le_total u 0 with h|h
  · exact (mul_nonpos_of_nonpos_of_nonneg h hy.1).trans (le_max_left ..)
  · exact (mul_le_of_le_one_right h hy.2).trans (le_max_right ..)

theorem silent (hc : Coeff A κ) (hu : u ≠ 0) (hv : v ≠ 0)
    (hz : z + relu u + relu v ≤ -3/4) :
    (crossScore u v z)^2 ≤ Tgt A κ u v * sqScore u v z := by
  have hs : 0 ≤ (3:ℝ)/4 := by norm_num
  have ht : (3:ℝ)/4 ≤ 1 := by norm_num
  letI := inputLaw_probability 2 hs ht
  have q0 := le_max_left (0:ℝ) u
  have q1 := le_max_left (0:ℝ) v
  have q2 := le_max_right (0:ℝ) u
  have q3 := le_max_right (0:ℝ) v
  have hzn : ∀ p : ℕ, 0 < p → vertex p u v z = 0 := by
    intro p hp
    unfold relu at hz
    unfold vertex relu
    rw [max_eq_left (by linarith : z ≤ 0), max_eq_left (by linarith : z+u ≤ 0),
      max_eq_left (by linarith : z+v ≤ 0), max_eq_left (by linarith : z+u+v ≤ 0)]
    simp [zero_pow hp.ne']
  let X (x : Rank.X 2) := relu (affineRow ![u,v] (1+z) x)
  let μ := inputLaw 2 (3/4)
  let a := vertex 2 u v (1+z)
  let b := vertex 3 u v (1+z)
  have i2 : Integrable (fun x => X x^2) μ := moment_integrable hs ht _ _ _
  have i3 : Integrable (fun x => X x^3) μ := moment_integrable hs ht _ _ _
  have e2 : (∫ x, X x^2 ∂μ) = a := vertex_correct (by decide) hu hv _
  have e3 : (∫ x, X x^3 ∂μ) = b := vertex_correct (by decide) hu hv _
  have hx : ∀ᵐ x ∂μ, 0 ≤ X x ∧ X x ≤ 1/4 := by
    filter_upwards [inputLaw_ae_unit 2 hs ht] with x hx
    refine ⟨le_max_left ..,max_le (by norm_num) ?_⟩
    simp [affineRow,Fin.sum_univ_two]
    linarith only [hz,silent_factor u (x 0) ⟨hx.1 _,hx.2 _⟩,
      silent_factor v (x 1) ⟨hx.1 _,hx.2 _⟩]
  have eb : 0 ≤ b := by
    rw [← e3]
    apply integral_nonneg_of_ae
    filter_upwards [hx] with x h
    exact pow_nonneg h.1 _
  have ea : b ≤ a := by
    rw [← e2,← e3]
    apply integral_mono_ae i3 i2
    filter_upwards [hx] with x h
    linarith only [mul_le_mul_of_nonneg_right h.2 (sq_nonneg (X x)),sq_nonneg (X x)]
  have es : 4*a^2 ≤ b := by
    have ey : (∫ x, 8*a * X x^2 ∂μ) ≤ ∫ x, X x^3 + 4*a^2 ∂μ := by
      apply integral_mono_ae (i2.const_mul _) (i3.add (integrable_const _))
      filter_upwards [hx] with x h
      change 8*a * X x^2 ≤ X x^3 + 4*a^2
      linarith only [mul_nonneg h.1 (sq_nonneg (X x-4*a)),
        mul_le_mul_of_nonneg_left h.2 (sq_nonneg a)]
    rw [integral_const_mul,integral_add i3 (integrable_const _),e2,e3,integral_const,
      measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at ey
    linarith only [ey]
  rw [crossScore,sqScore,hzn 2 (by decide),hzn 3 (by decide)]
  change (a/8 - (b-0)/24)^2 ≤ Tgt A κ u v * (3/4*0 + (b-0)/12)
  linarith only [pow_le_pow_left₀ (by linarith only [ea,eb] : 0 ≤ a/8 - (b-0)/24)
    (show a/8 - (b-0)/24 ≤ a/8 by linarith only [eb]) 2,
    mul_le_mul_of_nonneg_right (uniform_floor (u:=u) (v:=v) hc) eb, es,eb]

/-- The unsolved box matches the interior check of the fixed-activation note.
The offset B of that note equals z + relu u + relu v for our signed slopes. -/
def InteriorMargin (A κ : ℝ) : Prop :=
  ∀ (u v z : ℝ), |u| ∈ Icc (17/100:ℝ) (29/20) →
    |v| ∈ Icc (17/100:ℝ) (29/20) → -3/4 < z + relu u + relu v →
    z + relu u + relu v < |u|+|v| →
    (crossScore u v z)^2 ≤ Tgt A κ u v * sqScore u v z

theorem interior_to_margin (hc : Coeff A κ) (hm : InteriorMargin A κ) : Margin A κ := by
  intro u v z hu hv _
  have hn {x : ℝ} (hx : 17/100 ≤ |x|) : x ≠ 0 := by rintro rfl; norm_num at hx
  rcases le_or_gt (z+relu u+relu v) (-3/4) with h|h
  · exact silent hc (hn hu.1) (hn hv.1) h
  rcases lt_or_ge (z+relu u+relu v) (|u|+|v|) with he|he
  · exact hm u v z hu hv h he
  apply affine hc (hn hu.1) (hn hv.1)
  have hh (x : ℝ) : relu x ≤ |x| ∧ relu x ≤ |x|+x := by
    unfold relu
    exact ⟨max_le (abs_nonneg _) (le_abs_self _),max_le (by linarith [neg_le_abs x])
      (by linarith [abs_nonneg x])⟩
  obtain ⟨h1,h2⟩ := hh u
  obtain ⟨h3,h4⟩ := hh v
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

#print axioms affine
#print axioms silent
#print axioms interior_to_margin
end
end MAIS.O4.V2.Slice
/-! # Anchor constants and exact outstanding certificate

For positive magnitudes u,v of negative partners the local formulas
at u=v=1/2 have the indicated two partial derivatives dH, dC.  Only
the explicit constants and their bounds are used in this reduction;
no stationarity or symmetry assumption enters the comparison. -/
open Set
namespace MAIS.O4.V2.Slice
noncomputable section
open O4FirstCap

def dH (b : ℝ) := b^5/480 - b^4/64 - 3*b^3/16 - b^2/32 - 29*b/768 - 19/1536
def dC (b : ℝ) := -b^5/960 - b^4/128 + b^2/64 - 19*b/1536 - 13/1024
def κ0 (b : ℝ) :=
    (Pencil.C b / Pencil.H b)*dC b - (Pencil.C b / Pencil.H b)^2*dH b/2

variable {b : ℝ} (hb : b ∈ Icc (0:ℝ) (1/2)) (hn : Pencil.N b = 0)

include hb hn in
theorem coeff_bounds : Coeff (A b) (κ0 b) := by
  obtain ⟨bl,bu⟩ := Pencil.narrow hb hn
  have ll := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 18376372985439/1000000000000000) bl.le
  have uu := pow_le_pow_left₀ hb.1 bu.le
  have hc : 12917/1000000 ≤ -dC b ∧ -dC b ≤ 12918/1000000 := by
    unfold dC
    constructor
    · linarith only [ll 5,ll 4,uu 2,bl]
    · linarith only [uu 5,uu 4,ll 2,bu]
  have hh : 13075/1000000 ≤ -dH b ∧ -dH b ≤ 13076/1000000 := by
    unfold dH
    constructor
    · linarith only [uu 5,ll 4,ll 3,ll 2,bl]
    · linarith only [ll 5,uu 4,uu 3,uu 2,bu]
  obtain ⟨⟨cl,cu⟩,hl,hu⟩ := Pencil.bracket hb hn
  have hpos : 0 < Pencil.H b := by linarith only [hl]
  let r := Pencil.C b / Pencil.H b
  have rl : 1067/1000 ≤ r := (le_div_iff₀ hpos).mpr (by linarith only [hu,cl])
  have ru : r ≤ 1068/1000 := (div_le_iff₀ hpos).mpr (by linarith only [hl,cu])
  have hr : 0 ≤ r := by linarith only [rl]
  have xc := mul_le_mul_of_nonneg_left hc.1 hr
  have yc := mul_le_mul_of_nonneg_left hc.2 hr
  have xh := mul_le_mul_of_nonneg_left hh.1 (sq_nonneg r)
  have yh := mul_le_mul_of_nonneg_left hh.2 (sq_nonneg r)
  refine ⟨?_,?_,?_⟩
  · apply (le_div_iff₀ hpos).mpr
    linarith only [hu,pow_le_pow_left₀
      (by norm_num : (0:ℝ) ≤ 70873450697210/1000000000000000) cl.le 2]
  · change -(4/625) ≤ r*dC b - r^2*dH b/2
    linarith only [yc,xh,ru,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1067/1000) rl 2]
  · change r*dC b - r^2*dH b/2 ≤ -(63/10000)
    linarith only [xc,yh,rl,pow_le_pow_left₀ hr ru 2]

include hb hn in
/-- The exact gate for §5.3. No optimizer hypothesis or assumed calculus. -/
theorem frontier_of_interior (hm : InteriorMargin (A b) (κ0 b)) :
    frontier 3 2 (3/4) (1/2) = 1/4 - 3 * Pencil.C b ^ 2 / Pencil.H b := by
  have hc := coeff_bounds hb hn
  have h := value_of_margin hb hn (by linarith only [hc.1,hc.2.1])
    (show κ0 b ≤ 0 by linarith only [hc.2.2]) (interior_to_margin hc hm)
  unfold Endpoint.P at h
  rwa [show 1 - (1:ℝ)/4 = 3/4 by norm_num] at h

#print axioms coeff_bounds
#print axioms frontier_of_interior
end
end MAIS.O4.V2.Slice

