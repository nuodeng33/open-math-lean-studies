import FiniteLowerFiber
set_option autoImplicit false
namespace StructureCompetition.Physical45.CompensationRoots
noncomputable section
open Set
private def h : ℝ := -1/3
private def j : ℝ := -671/516
private def m : ℝ := -783751277/183184128
private def M : ℝ := -1/3-2*m
def zeroArm (y : ℝ) : ℝ := (-335168271/68474599)+(-233098274/68474599)*y^1+(2763673/136949198)*y^2
def reciprocalRows (v Y z : ℝ) : ℝ × ℝ :=
 let x := -1-Y
 let D := 1-4*v*x
 let B := Y+v
 let J := (1+4*x*Y-z*D)/2
 let K := (2*Y+4*x*Y^2-2*z*Y*D+v*(1-z^2*D))/4
 let arm := Y+v*z
 let ph3 := ((1)+v*((-1)-(1)))-J
 let ph2 := ((0)+v*((0)-(0)))-K
 let c0 := ((155/258)+v*((407/258)-(155/258)))-h*B-j-2*x
 let c1 := ((-889/258)+v*((953/516)-(-889/258)))-j*B-J-h*ph3
 let c2 := ((2981/516)+v*((869/258)-(2981/516)))-j*ph3-ph2
 let d0 := ((814281965/91592064)+v*((762497903/91592064)-(814281965/91592064)))-m-h*(2*j*v+1)
 let d1 := ((-2195570761/91592064)+v*((51748235/20353792)-(-2195570761/91592064)))-B*m-h*c0-v*j^2-j-x
 let d2 := ((6596951591/183184128)+v*((387211765/91592064)-(6596951591/183184128)))-j*c0-c1-m*ph3
 let f := c2-(1-z)*c0/2-arm*c1
 let q := d2-(1-z)*d0/2-arm*d1
 (f+2*j/M*q,q)

theorem reciprocal_contact (y z : ℝ) :
 reciprocalRows 0 y z = (0,0) ↔ Phi y=0 ∧ z=zeroArm y := by
 have id : reciprocalRows 0 y z = ((-11/205423797)*Phi y,M*(z-zeroArm y)) := by
   apply Prod.ext <;> dsimp [reciprocalRows,zeroArm,h,j,m,M,Phi] <;> ring
 rw [id,Prod.mk.injEq]
 have hn : M ≠ 0 := by norm_num [M,m]
 constructor
 · rintro ⟨hf,hq⟩
   exact ⟨(mul_eq_zero.mp hf).resolve_left (by norm_num), sub_eq_zero.mp ((mul_eq_zero.mp hq).resolve_left hn)⟩
 · rintro ⟨hp,rfl⟩;simp [hp]

/- The genuine reciprocal rows are the two ordinary lower rows up to an
invertible triangular transformation whenever the reciprocal position is nonzero. -/
set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
theorem reciprocal_finite (y v z : ℝ) (hv : v≠0) :
 let Y := y-tangentSlope y*v
 let a := Y+v*z
 let w := lowerRows y v⁻¹ a
 reciprocalRows v Y z = (v*w.1+2*j/M*(v*w.2),v*w.2) := by
 dsimp [reciprocalRows,lowerRows,h,j,m,M]
 apply Prod.ext <;> dsimp <;> field_simp [hv] <;> ring

/-- The reversed degree-five position eliminant has exactly a double zero
at v=0, not a higher contact; the residual is nonzero there. -/
def residual (y v : ℝ) : ℝ := pos3 y + pos2 y*v + pos1 y*v^2 + pos0 y*v^3
theorem reciprocal_order_two {y : ℝ} (hy : y ∈ Ioo lo hi) :
    residual y 0 ≠ 0 ∧ ∀ v : ℝ, v^5 * finiteTest y v⁻¹ = v^2 * residual y v := by
 constructor
 · simpa [residual] using ne_of_lt (finite_signs hy).2.2.2.2.2
 · intro v
   by_cases hv : v = 0
   · simp [hv]
   · unfold finiteTest residual
     field_simp [hv]; ring

theorem reciprocal_all {y : ℝ} (hy : y ∈ Ioo lo hi) (hp : Phi y=0) (v z : ℝ) :
  reciprocalRows v (y-tangentSlope y*v) z = (0,0) ↔
    (v=0 ∧ z=zeroArm y) ∨ (v≠0 ∧ finiteTest y v⁻¹ = 0 ∧
      y-tangentSlope y*v+v*z = y - q0 y v⁻¹ / q1 y v⁻¹) := by
  by_cases hv : v=0
  · simpa [hv,hp] using (reciprocal_contact y z)
  · rw [reciprocal_finite y v z hv,Prod.mk.injEq]
    simp only [hv,false_and,false_or]
    rw [← finite_lower_fiber hy hp]
    constructor
    · rintro ⟨a,b⟩
      have hb := (mul_eq_zero.mp b).resolve_left hv
      rw [hb,mul_zero,mul_zero,add_zero] at a
      exact ⟨hv,(mul_eq_zero.mp a).resolve_left hv,hb⟩
    · rintro ⟨_,a,b⟩;simp [a,b]

#print axioms reciprocal_contact
#print axioms reciprocal_finite
#print axioms reciprocal_order_two
#print axioms reciprocal_all
end
end StructureCompetition.Physical45.CompensationRoots

