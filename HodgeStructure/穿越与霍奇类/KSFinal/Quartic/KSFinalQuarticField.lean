import KSFinalRadicals

namespace KSFinal
noncomputable section
namespace Quartic


def encode : (Fin 4 → ℚ) →ₗ[ℚ] ℝ where
  toFun a := (a 0 : ℝ) + a 1*s + a 2*t + a 3*(s*t)
  map_add' x y := by
    simp only [Pi.add_apply,Rat.cast_add]
    ring
  map_smul' r x := by
    simp only [Pi.smul_apply,smul_eq_mul,Rat.cast_mul,RingHom.id_apply,Rat.smul_def]
    ring

theorem encode_val (a b c d : ℚ) :
    encode ![a,b,c,d] = (a:ℝ)+b*s+c*t+d*(s*t) := rfl

theorem encode_inj : Function.Injective encode := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x h
  obtain ⟨a,b,c,d⟩ := independent (x 0) (x 1) (x 2) (x 3) h
  funext i
  fin_cases i <;> first | exact a | exact b | exact c | exact d

theorem times_s {x : ℝ} (hx : x∈encode.range) : s*x ∈ encode.range := by
  obtain ⟨a,rfl⟩ := hx
  refine ⟨![2*a 1,a 0,2*a 3,a 2],?_⟩
  rw [encode_val]
  change _ = s*((a 0:ℝ)+a 1*s+a 2*t+a 3*(s*t))
  push_cast
  linear_combination -((a 1:ℝ)+a 3*t)*s_sq

theorem times_t {x : ℝ} (hx : x∈encode.range) : t*x ∈ encode.range := by
  obtain ⟨a,rfl⟩ := hx
  refine ⟨![3*a 2,3*a 3,a 0,a 1],?_⟩
  rw [encode_val]
  change _ = t*((a 0:ℝ)+a 1*s+a 2*t+a 3*(s*t))
  push_cast
  linear_combination -((a 2:ℝ)+a 3*s)*t_sq

theorem rat_mem (a : ℚ) : (a:ℝ) ∈ encode.range := by
  refine ⟨![a,0,0,0],?_⟩
  rw [encode_val]
  simp

def fieldAlgebra : Subalgebra ℚ ℝ where
  carrier := encode.range
  zero_mem' := encode.range.zero_mem
  add_mem' := encode.range.add_mem
  one_mem' := by simpa using rat_mem 1
  algebraMap_mem' := fun a => rat_mem a
  mul_mem' := by
    rintro x y ⟨a,rfl⟩ hy
    have hs := times_s hy
    have ht := times_t hy
    have hst := times_s ht
    have hm := encode.range.add_mem
      (encode.range.add_mem (encode.range.add_mem
        (encode.range.smul_mem (a 0) hy) (encode.range.smul_mem (a 1) hs))
        (encode.range.smul_mem (a 2) ht)) (encode.range.smul_mem (a 3) hst)
    change ((a 0:ℝ)+a 1*s+a 2*t+a 3*(s*t))*y ∈ encode.range
    simpa only [Rat.smul_def,add_mul,mul_assoc] using hm

theorem rank_four : Module.finrank ℚ fieldAlgebra = 4 := by
  change Module.finrank ℚ encode.range = 4
  rw [← (LinearEquiv.ofInjective encode encode_inj).finrank_eq,Module.finrank_pi,
    Fintype.card_fin]

theorem inv_closed : ∀ x ∈ fieldAlgebra, x⁻¹ ∈ fieldAlgebra := by
  have : FiniteDimensional ℚ fieldAlgebra :=
    FiniteDimensional.of_finrank_pos (by rw [rank_four];decide)
  intro x hx
  by_cases hz : x=0
  · rw [hz,inv_zero]
    exact fieldAlgebra.zero_mem
  let u : fieldAlgebra := ⟨x,hx⟩
  have hin : Function.Injective (LinearMap.mulLeft ℚ u) := by
    intro a b h
    exact Subtype.ext (mul_left_cancel₀ hz (congrArg Subtype.val h))
  obtain ⟨v,hv⟩ := LinearMap.surjective_of_injective hin 1
  have he : x * v.val = 1 := congrArg Subtype.val hv
  rw [inv_eq_of_mul_eq_one_right he]
  exact v.property

def field4 : IntermediateField ℚ ℝ := fieldAlgebra.toIntermediateField inv_closed

theorem field_degree : Module.finrank ℚ field4 = 4 := rank_four

theorem s_mem : s∈field4 := by
  have h := times_s (rat_mem 1)
  simpa using (show s*(1:ℚ) ∈ field4 from h)

theorem t_mem : t∈field4 := by
  have h := times_t (rat_mem 1)
  simpa using (show t*(1:ℚ) ∈ field4 from h)

end Quartic
end
end KSFinal
