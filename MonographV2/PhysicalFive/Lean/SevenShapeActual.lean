import SevenArmFrame

/-! Evaluate the genuine nilpotent factor shape at pairs of marks. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenActual
open Marks45 BoxCheck.Four Set
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000

def val4 (v : ℝ) (d : Thirteen) := d 0+d 1+v*d 2
def val3 (_v : ℝ) (d : Thirteen) := d 7+2*d 0*d 1+d 2/2
def val2 (v : ℝ) (d : Thirteen) := d 8+d 0*(d 1)^2+(d 1)*(d 2)/2+v*(d 2)^2/4

theorem pure_at_mark (k n v Y Z : ℝ) :
    val4 v (armCore k n v Y Z) = -1+v ∧
    val3 v (armCore k n v Y Z) = 1-2*v ∧
    val2 v (armCore k n v Y Z) = 0 ∧
    armCore k n v Y Z 9 = -1+4*v := by
  refine ⟨?_,?_,?_,rfl⟩ <;> norm_num [val4,val3,val2,armCore] <;> ring

theorem pure_quotient (z : Marks45.Chart) (v V : ℝ)
    (hs : z.2.2.2.1 = v+V) (hp : z.2.2.2.2 = v*V) :
    let P := interpolate z v
    let Q := interpolate z V
    (V-v)*pure4 z = V*val4 v P-v*val4 V Q ∧
      (V-v)*pure3 z = V*val3 v P-v*val3 V Q ∧
      (V-v)*pure2 z = V*val2 v P-v*val2 V Q ∧
      (V-v)*z.2.1 9 = V*P 9-v*Q 9 := by
  simp only [pure4,pure3,pure2,offset4,offset3,offset2,hs,hp,val4,val3,val2,
    interpolate,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

theorem shape_values (y v V : ℝ) (h : v ≠ V ∨ (v = 0 ∧ V = 0)) :
    let z := chart y v V
    pure4 z = -1 ∧ pure3 z = 1 ∧ pure2 z = 0 ∧ z.2.1 9 = -1 := by
  have hu (a : ℝ) :
      val4 a (mark y a) = -1+a ∧ val3 a (mark y a) = 1-2*a ∧
      val2 a (mark y a) = 0 ∧ mark y a 9 = -1+4*a := pure_at_mark ..
  rcases h with ne | ⟨rfl,rfl⟩
  · obtain ⟨a,b,c,d⟩ := hu v
    obtain ⟨e,f,g,j⟩ := hu V
    have hx := pure_quotient (chart y v V) v V rfl rfl
    simp only [mark_left,mark_right,a,b,c,d,e,f,g,j] at hx
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hx
    have hm := sub_ne_zero.mpr ne.symm
    refine ⟨mul_left_cancel₀ hm ?_,mul_left_cancel₀ hm ?_,
      mul_left_cancel₀ hm ?_,mul_left_cancel₀ hm ?_⟩
    · rw [h₁]; ring
    · rw [h₂]; ring
    · rw [h₃]; ring
    rw [h₄]; ring
  let z := chart y 0 0
  have hπ : z.2.2.2.2 = 0 := mul_zero _
  have hL : z.2.1 = mark y 0 := by
    simpa only [interpolate,zero_smul,add_zero] using mark_left y 0 0
  change pure4 z = -1 ∧ pure3 z = 1 ∧ pure2 z = 0 ∧ z.2.1 9 = -1
  obtain ⟨a,b,c,d⟩ := hu 0
  simp only [pure4,pure3,pure2,offset4,offset3,offset2,hπ,hL,zero_mul,mul_zero,sub_zero]
  simp only [val4,val3,val2,zero_mul,mul_zero,zero_div,add_zero,sub_zero] at a b c d
  exact ⟨a,by linarith only [b],by linarith only [c],d⟩

theorem physical_shape {y v V : ℝ} (_hy : y ∈ Ioo lo hi) (_hp : Phi y = 0)
    (_hv : listed y v) (_hV : listed y V) (h : v ≠ V ∨ (v = 0 ∧ V = 0)) :
    shape 0 (chart y v V) = ![-1,1,0,-1] := by
  obtain ⟨a,b,c,d⟩ := shape_values y v V h
  rw [nil_shape,nilValues,a,b,c,d]

#print axioms pure_at_mark
#print axioms pure_quotient
#print axioms shape_values
#print axioms physical_shape
end
end StructureCompetition.Physical45.CompensationRoots.SevenActual
