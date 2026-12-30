import KSFinalSevenTest

namespace KSFinal
noncomputable section
open Forms KSFull
namespace Actual

local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)


variable (L : Type*) [Field L] [CharZero L]

def universal (d : ℚ) (z : QMat) : Prop :=
  ∀ x y : Fin 8 → L, vDot L d x x = 1 → vDot L d y y = 1 → vDot L d x y = 0 →
    intertwines L d x y z

def coefficientForm (d : ℚ) (z : QMat) : Prop :=
  ∃ b ∈ multiplicity, ∃ c ∈ multiplicity,
    z = b.transpose + c.transpose * pos d

theorem form_iff_shared {d : ℚ} (hd : d ≠ 0) (z : QMat) :
    coefficientForm d z ↔ (system hd).shared 0 z.transpose := by
  rw [(system hd).shared_iff χ skew
    (fun i => (adjoint_fixed χ skew _).mpr (compatible hd i)) (by decide) (by decide),
    fixed_mult hd]
  constructor
  · rintro ⟨b,hb,c,hc,rfl⟩
    refine ⟨b,hb,c,hc,?_⟩
    rw [Matrix.transpose_add,Matrix.transpose_mul,
        Matrix.transpose_transpose,Matrix.transpose_transpose]
    rfl
  · rintro ⟨b,hb,c,hc,hz⟩
    refine ⟨b,hb,c,hc,?_⟩
    have ht := congrArg Matrix.transpose hz
    simp only [Matrix.transpose_transpose,Matrix.transpose_add,Matrix.transpose_mul,
      system,axes,Fin.cons_zero] at ht
    exact ht

theorem form_intertwines {d : ℚ} (hd : d ≠ 0) (z : QMat) (h : coefficientForm d z)
    (x y : Fin 8 → L) : intertwines L d x y z := by
  obtain ⟨b,hb,c,hc,rfl⟩ := h
  have he := normalPeriod L d x y
  have hu := mult_period L hd hb x y
  have hv := mult_period L hd hc x y
  unfold intertwines at he hu hv ⊢
  rw [map_add,map_mul,mul_add,add_mul,hu,← mul_assoc,hv,mul_assoc,he,mul_assoc]

/-- Seven rationally parametrized orthonormal pairs determine precisely
    the simultaneous intertwiners. The result also applies over ℝ. -/
theorem seven_test {d : ℚ} (hd : d ≠ 0) (z : QMat) :
    (universal L d z ↔ passes L d z) ∧
    (passes L d z ↔ coefficientForm d z) ∧
    (coefficientForm d z ↔ (system hd).shared 0 z.transpose) := by
  have hh := form_iff_shared hd z
  have hp : passes L d z → coefficientForm d z := fun h => hh.mpr (tests_shared L hd z h)
  have hu : universal L d z → passes L d z := by
    intro h i
    obtain ⟨a,b,c⟩ := probe_norm L d i
    exact h _ _ a b c
  have hc : coefficientForm d z → universal L d z :=
    fun h x y _ _ _ => form_intertwines L hd z h x y
  exact ⟨⟨hu,hc ∘ hp⟩,⟨hp,hu ∘ hc⟩,hh⟩

theorem shared_period_iff {d : ℚ} (hd : d ≠ 0) (z : QMat) :
    (system hd).shared 0 z ↔ universal L d z.transpose := by
  obtain ⟨ha,hb,hc⟩ := seven_test L hd z.transpose
  rw [ha,hb,hc,Matrix.transpose_transpose]

end Actual

end
end KSFinal
