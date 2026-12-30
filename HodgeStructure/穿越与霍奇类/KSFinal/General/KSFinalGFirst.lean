import KSFinalGTensors
import Mathlib.Analysis.Real.Sqrt

namespace KSFinal
noncomputable section
namespace Standard
open Filter Topology
variable {m r : ℕ}


abbrev Vector (m r : ℕ) (K : Type*) := Axis m r → K

def firstTensor (z : Vector m r ℚ) : ArrayT (Axis m r) ℚ 1 := fun i => z (i 0)
def castVec (z : Vector m r ℚ) : Vector m r ℝ := fun i => (z i:ℝ)
def axis (i : Axis m r) : Vector m r ℝ := Pi.single i 1

namespace Shape
variable (s : Shape m r)

theorem turn_entry (x y : Vector m r ℝ) (i j : Axis m r) :
    s.turn x y i j = (x i*y j - y i*x j)*(s.w j:ℝ) := by
  simp only [turn,rot,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,liftQ_val,
    Matrix.sub_apply,Matrix.single_apply,Rat.cast_sub,apply_ite (fun z : ℚ => (z:ℝ)),
    Rat.cast_zero,mul_sub,mul_ite,mul_zero,ite_and,Finset.sum_sub_distrib]
  simp
  ring

theorem first_value (x y : Vector m r ℝ) (z : Vector m r ℚ) (i : Fin 1 → Axis m r) :
    action (s.turn x y) (liftArray (firstTensor z)) i =
    x (i 0)*s.dot y (castVec z) - y (i 0)*s.dot x (castVec z) := by
  rw [action,Fin.sum_univ_one]
  simp only [inSlot,liftArray,firstTensor,Function.update_self,turn_entry,dot,castVec,
    Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem first_killed (x y : Vector m r ℝ) (z : Vector m r ℚ)
    (hx : s.dot x (castVec z)=0) (hy : s.dot y (castVec z)=0) :
    action (s.turn x y) (liftArray (firstTensor z)) = 0 := by
  funext i
  rw [s.first_value,hx,hy,mul_zero,mul_zero,sub_zero]
  rfl

theorem axis_dot (i : Axis m r) (x : Vector m r ℝ) :
    s.dot (axis i) x = x i * (s.w i:ℝ) := by
  simp [dot,axis,Pi.single_apply,ite_mul]

theorem dot_symm (x y : Vector m r ℝ) : s.dot x y = s.dot y x := by
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm (x i)]

theorem a_dot_b : s.dot (axis a) (axis b) = 0 := by rw [axis_dot];simp [axis,a,b]

theorem axis_self (i : Axis m r) : s.dot (axis i) (axis i) = s.w i := by
  rw [s.axis_dot]
  simp [axis]

theorem base_legal : s.legal (axis a) (axis b) := by
  rw [legal,axis_self,axis_self,w_a,w_b]
  exact ⟨Rat.cast_one,Rat.cast_one,s.a_dot_b⟩

theorem dot_add (x y z : Vector m r ℝ) : s.dot (x+y) z = s.dot x z + s.dot y z := by
  simp only [dot,Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem dot_scale (u : ℝ) (x y : Vector m r ℝ) : s.dot (u • x) y = u*s.dot x y := by
  simpa using s.dot_scaled x y u 1

theorem neg_other (i : Axis m r) (ha : i≠a) (hb : i≠b) : s.w i < 0 := by
  rcases cases_axis i with rfl|rfl|⟨j,rfl⟩|⟨j,rfl⟩
  · exact (ha rfl).elim
  · exact (hb rfl).elim
  · exact neg_neg_of_pos (s.hp j)
  · exact neg_neg_of_pos (s.hq j)

def tilt (i : Axis m r) := Real.sqrt (1-(s.w i:ℝ)) • axis a + axis i

theorem tilt_legal (i : Axis m r) (ha : i≠a) (hb : i≠b) :
    s.legal (s.tilt i) (axis b) := by
  have hw : (s.w i:ℝ) < 0 := by exact_mod_cast s.neg_other i ha hb
  have hn : 0 ≤ 1-(s.w i:ℝ) := by linarith
  have hia : s.dot (axis i) (axis a) = 0 := by rw [axis_dot];simp [axis,ha]
  have hib : s.dot (axis i) (axis b) = 0 := by rw [axis_dot];simp [axis,hb]
  have hh : s.dot (axis a) (axis i) = 0 := (s.dot_symm _ _).trans hia
  refine ⟨?_,s.base_legal.2.1,?_⟩
  · rw [tilt,s.dot_add,s.dot_scale,s.dot_symm (axis a),s.dot_symm (axis i),
        s.dot_add,s.dot_add,s.dot_scale,s.dot_scale,hia,hh,axis_self,axis_self,
        w_a,Rat.cast_one,mul_one,add_zero,mul_zero,zero_add,← pow_two,Real.sq_sqrt hn]
    ring
  rw [tilt,s.dot_add,s.dot_scale,s.a_dot_b,hib,mul_zero,add_zero]

end Shape

end Standard
end
end KSFinal
