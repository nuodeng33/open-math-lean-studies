import KSFinalSScalars

namespace KSFinal
noncomputable section
namespace Signal
open Forms


open KSFull KSFinal.Actual KSFinal.Quartic KSFinal.Budget
variable {d : ℚ}
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)


variable (hd : d≠0) (B : TraceFrame (system hd).Z (tr ℚ KSFull.C) 4)

abbrev Encoding := Matrix Port Port ℚ

def encode : Actual.O →ₗ[ℚ] Encoding where
  toFun M := Matrix.of fun p q => gap (cell (system hd) χ skew B 0 p q M)
  map_add' M N := by
    ext p q
    simp only [Matrix.of_apply,Matrix.add_apply,cell,mul_add,add_mul,map_add]
  map_smul' c M := by
    ext p q
    simp only [Matrix.of_apply,Matrix.smul_apply,cell,mul_smul_comm,smul_mul_assoc,
      map_smul,RingHom.id_apply]

theorem encode_val (M : Actual.O) (p q : Port) :
    encode hd B M p q=gap (cell (system hd) χ skew B 0 p q M) := rfl

theorem system_adj (i : Axis) :
    (adjoint χ skew).ρ ((system hd).E i)=(system hd).E i :=
  (adjoint_fixed χ skew _).mpr (compatible hd i)

theorem cell_formula (M : Actual.O) (hm : M∈equivariant (system hd) 0) (p q : Port) :
    cell (system hd) χ skew B 0 p q M =
    first (cell (system hd) χ skew B 0 p q M) • restriction hd B +
      encode hd B M p q • wanted d := by
  obtain ⟨a,b,he⟩ := cell_two (system hd) χ skew (system_adj hd) B (by decide) (by decide)
    0 p q M hm
  rw [target hd] at he
  change _ = a • restriction hd B + b • wanted d at he
  rw [encode_val,he,map_add,map_smul,map_smul,map_add,map_smul,map_smul,
    (target_scalars hd).1,(target_scalars hd).2,
    (restriction_scalars hd B).1,(restriction_scalars hd B).2]
  simp

theorem actual_ports (p : Port) :
    enter (system hd) χ skew B 0 p∈background ℝ d ∧
      leave (system hd) χ skew B 0 p∈background ℝ d := by
  rw [background_eq ℝ hd]
  exact ports_free (system hd) χ skew B 0 p

theorem zero_test (M : Actual.O) (hm : M∈equivariant (system hd) 0) :
    encode hd B M=0 ↔ mixed d*M*mixed d∈background ℝ d := by
  have he := detect (system hd) χ skew (system_adj hd) B (by decide) (by decide) 0 M
  rw [← background_eq ℝ hd,← mixed_eq hd] at he
  rw [he]
  constructor
  · intro h p q
    rw [cell_formula hd B M hm p q,h,Matrix.zero_apply,zero_smul,add_zero]
    exact (background ℝ d).smul_mem (restriction_free hd B) _
  intro h
  ext p q
  exact gap_free hd _ (h p q)

theorem read_once (M : Actual.O) (hm : M∈equivariant (system hd) 0)
    (p q : Port) (h : encode hd B M p q≠0) :
    wanted d=(encode hd B M p q)⁻¹ •
      (cell (system hd) χ skew B 0 p q M -
      first (cell (system hd) χ skew B 0 p q M) • restriction hd B) := by
  have he := cell_formula hd B M hm p q
  conv_rhs => arg 2;lhs;rw [he]
  rw [add_sub_cancel_left,inv_smul_smul₀ h]

end Signal
end
end KSFinal
