import MAISO4Chart
/-! # Determinant identities supply both first correction terms, without angles -/
open scoped BigOperators Classical Topology
open Filter Set MeasureTheory
namespace MAIS.O4.Endpoint
noncomputable section
open O4FirstCap Rank SparseUniform

variable {q K r : ℝ} {p : Chart}

def capCorrection (q r : ℝ) (p : Chart) :=
  (2*(A q*(p 0+p 1)+r*p 0*p 1)*(1+r*p 7)-
    r*diagProd q r p*(1+r*p 7)-bend p)/(4*A q)
def correction (q r : ℝ) (p : Chart) :=
  (-A q*p 7*(p 5+p 6)^2+bend p)/(A q*(1+r*p 7))
def excess (p : Chart) := p 2^2 - p 0*p 1

theorem Sample.magnitude (h : Admissible q K) (s : Sample q r p) :
    A q/2*(1+r*p 7)+r*capCorrection q r p ≤ mag (p 5) (p 6)^2 := by
  have hl : (2-r^2)*diagProd q r p*(1+r*p 7) ≤ side q r p := by
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos s.pos)).mp
    linarith only [s.det,mul_le_mul_of_nonneg_right s.cap s.diag.le]
  apply (mul_le_mul_iff_right₀ (show 0 < 4*A q by linarith [h.pos])).mp
  unfold mag capCorrection
  rw [mul_add,←mul_assoc (4*A q) r,mul_comm (4*A q) r,mul_assoc r (4*A q),
    mul_div_cancel₀ _ (by linarith [h.pos] : 4*A q ≠ 0)]
  unfold diagProd side at *
  linarith only [hl]

theorem Sample.aperture_id (h : Admissible q K) (s : Sample q r p) :
    aperture p = r*((p 5+p 6)^2+excess p/A q+r*correction q r p) := by
  have he := s.det
  have ha := h.pos
  have hc := s.diag
  have hr := s.pos
  unfold diagProd side at he
  unfold aperture excess correction
  field_simp
  apply (mul_right_cancel₀ (show r ≠ 0 from hr.ne'))
  linear_combination he

theorem Sample.excess_le (h : Admissible q K) (s : Sample q r p) :
    excess p/A q ≤ 4*mass p + 2*r^2*radii p^2 ∧ p 2^2 ≤ mass p + r^2*radii p^2 := by
  have hb := pow_le_pow_left₀ s.lo s.hi 2
  rw [mul_pow] at hb
  have hy := opening_square (p 0) (p 1) 0 (p 2)
  simp only [add_zero,sub_zero] at hy
  unfold aperture at hb
  have hx : p 2^2 ≤ mass p + r^2*radii p^2 := by
    unfold mass
    linarith only [hb,hy,sq_nonneg (p 3),sq_nonneg (p 4)]
  refine ⟨(div_le_iff₀ h.pos).mpr ?_,hx⟩
  have hu : 0 ≤ 4*mass p+2*r^2*radii p^2 := by unfold mass; positivity
  have hh := mul_le_mul_of_nonneg_left h.al.le hu
  unfold mass at *
  unfold excess
  linarith only [hh,hx,sq_nonneg (p 0+p 1),sq_nonneg (p 0),sq_nonneg (p 1),sq_nonneg (p 3),
    sq_nonneg (p 4),sq_nonneg (r*radii p)]

#print axioms Sample.aperture_id
#print axioms Sample.magnitude
#print axioms Sample.excess_le

end
end MAIS.O4.Endpoint
