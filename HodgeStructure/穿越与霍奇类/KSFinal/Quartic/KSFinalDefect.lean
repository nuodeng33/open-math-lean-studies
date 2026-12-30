import KSFinalDivisorRead

namespace KSFinal
noncomputable section
namespace Quartic


open KSFull KSFinal.Actual KSFinal.Forms KSClifford
variable {d : ℚ} {x y : Fin 8 → ℝ}

local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)


/-- The same test works for every parameter d and every complete period. -/
def defect : Packet →ₗ[ℚ] QMat where
  toFun ω := readMap ω (Actual.factor * trial) - Actual.factor * readMap ω trial
  map_add' ω η := by
    simp only [map_add,LinearMap.add_apply,mul_add]
    abel
  map_smul' r ω := by
    simp only [map_smul,LinearMap.smul_apply,smul_sub,mul_smul_comm,RingHom.id_apply]

def testUnit : QMatˣ := table.word four * table.word five

theorem testUnit_val : testUnit.val = Actual.factor * trial := rfl

def certificate : Packet →ₗ[ℚ] ℚ :=
  (1536:ℚ)⁻¹ • ((tr ℚ KSFull.C).comp
    ((LinearMap.mulLeft ℚ (testUnit⁻¹).val).comp defect))

theorem defect_val (ω : Packet) :
    defect ω = read ω (Actual.factor*trial) - Actual.factor * read ω trial := rfl

theorem certificate_val (ω : Packet) :
    certificate ω = (1536:ℚ)⁻¹ * ((testUnit⁻¹).val * defect ω).trace := by
  rw [certificate,LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.comp_apply,smul_eq_mul]
  rfl

theorem defect_zero (hd : d ≠ 0) (he : vDot ℝ d x y=0) (hc : complete d x y)
    {ω : Packet} (h : ω∈generatedByTwo d x y) : defect ω=0 := by
  have hm := read_products he h
  rw [maps_eq hc] at hm
  rw [defect_val,sub_eq_zero]
  exact (uniform_pair ℝ hd).2.2 _ hm

theorem certificate_zero (hd : d ≠ 0) (he : vDot ℝ d x y=0) (hc : complete d x y)
    {ω : Packet} (h : ω∈generatedByTwo d x y) : certificate ω=0 := by
  rw [certificate_val,defect_zero hd he hc h,mul_zero,Matrix.trace_zero,mul_zero]

theorem table_signal (r : Finset Axis) (z : QMat)
    (h : table.signs r z) (he : (adjoint Actual.χ Actual.skew).ρ z = z) :
    read observedQ z = (if r.card = 8 then (46:ℚ) else (4*(r.card:ℚ)-18)) • z := by
  have h1 : tr ℚ KSFull.C 1 = (32:ℕ) := by
    exact (Matrix.trace_one (n := KSFull.C) (R := ℚ)).trans (by norm_num [KSFull.C])
  have hv : tr ℚ KSFull.C 1 ≠ 0 := by rw [h1];norm_num
  rw [read,← packet_measured one_ne_zero,
    observe_packet table Actual.χ Actual.skew (compatible one_ne_zero) hv,
    mul_apply_eq_comp,(adjoint Actual.χ Actual.skew).mask_fixed he]
  exact full_signal table Actual.χ Actual.skew (compatible one_ne_zero) (by decide)
    (by decide) r z h he

end Quartic
end
end KSFinal
