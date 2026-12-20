module
public import FrameLaw
@[expose] public section

/-! A strict crossing has probability θ/π. -/
open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal
noncomputable section
namespace MAIS.CoinLine.Mixed.Geometry

variable {v : ℝ≥0} {x y : Point}

theorem quotient_sign {a b r : ℝ} (hr : 0 < r) :
    a * (a+r*b) < 0 ↔ a/b ∈ Ioo (-r) 0 := by
  by_cases hb : b = 0
  · rw [hb,mul_zero,add_zero,div_zero]
    simp [not_lt.mpr (mul_self_nonneg a)]
  have he : a * (a+r*b) = (a/b * (a/b + r)) * b^2 := by field_simp
  rw [he,mul_neg_iff,mem_Ioo]
  have hb' := sq_pos_of_ne_zero hb
  constructor
  · intro h
    rcases h with ⟨_,h⟩|⟨h,_⟩
    · exact False.elim (hb'.not_ge h.le)
    · rcases mul_neg_iff.mp h with h|h <;> constructor <;> linarith
  · intro h
    exact Or.inr ⟨mul_neg_of_neg_of_pos h.2 (by linarith [h.1]),hb'⟩

def crossing (x y : Point) := {u : Hidden | gate u x * gate u y < 0}

theorem crossing_m (x y : Point) : MeasurableSet (crossing x y) :=
  measurableSet_lt (by unfold gate; fun_prop) measurable_const

theorem frame_quotient (hd : 0 < Δ x y) (hb : 0 < ip x y) (u : Hidden) :
    (frame x y u).2.1 * ((frame x y u).2.1 + √(Δ x y) / ip x y * (frame x y u).2.2)
      = gate u x * gate u y / ip x y := by
  have ha : 0 < ip x x := by unfold ip; nlinarith [sq_nonneg x.1,sq_nonneg x.2]
  simp only [frame,LinearMap.coe_mk,AddHom.coe_mk]
  field_simp
  rw [Real.sq_sqrt ha.le]
  ring

theorem crossing_prob (hv : v ≠ 0) (hd : 0 < Δ x y) (hb : 0 < ip x y) :
    (hiddenLaw v).real (crossing x y) = arctan √(Δ x y / (ip x y)^2) / π := by
  let r := √(Δ x y)/ip x y
  have hr : 0 < r := by unfold r; positivity
  have hm : MeasurableSet (xy (Ioo (-r) 0)) := measurableSet_Ioo.preimage
    (measurable_fst.div measurable_snd)
  have he : crossing x y = frame x y ⁻¹' ((univ : Set ℝ) ×ˢ xy (Ioo (-r) 0)) := by
    ext u
    change gate u x * gate u y < 0 ↔
      (frame x y u).1 ∈ univ ∧ (frame x y u).2.1 / (frame x y u).2.2 ∈ Ioo (-r) 0
    rw [and_iff_right (mem_univ _),←quotient_sign hr]
    unfold r
    rw [frame_quotient hd hb,
      div_lt_iff₀ hb,zero_mul]
  rw [he,rotation_law hv (frame_norm hd) (MeasurableSet.univ.prod hm),
    measureReal_prod_prod,probReal_univ,one_mul,plane_interval hv hr.le,
    Real.sqrt_div hd.le,Real.sqrt_sq hb.le]

#print axioms crossing_prob
end MAIS.CoinLine.Mixed.Geometry
