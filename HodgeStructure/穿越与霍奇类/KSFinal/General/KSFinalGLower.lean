import KSFinalGFirst
namespace KSFinal
noncomputable section
namespace Standard
open Filter Topology
variable {m r : ℕ}

variable {I A : Type} [CommRing A] [Algebra ℚ A]

namespace Shape
variable (s : Shape m r)

theorem first_none (z : Vector m r ℚ)
    (h : ∀ x y, s.legal x y → action (s.turn x y) (liftArray (firstTensor z)) = 0) :
    z=0 := by
  have hA : s.dot (axis a) (castVec z) = 0 := by
    have ht := s.first_value (axis a) (axis b) z (fun _ => b)
    rw [h _ _ s.base_legal] at ht
    simpa [axis,a,b] using ht.symm
  have hB : s.dot (axis b) (castVec z) = 0 := by
    have ht := s.first_value (axis a) (axis b) z (fun _ => a)
    rw [h _ _ s.base_legal] at ht
    simpa [axis,a,b] using ht.symm
  funext i
  have hz : s.dot (axis i) (castVec z) = 0 := by
    by_cases ha : i=a
    · rw [ha]
      exact hA
    by_cases hb : i=b
    · rw [hb]
      exact hB
    have ht := s.first_value (s.tilt i) (axis b) z (fun _ => b)
    rw [h _ _ (s.tilt_legal i ha hb),hB,mul_zero,zero_sub,
      show axis b b = (1:ℝ) by simp [axis],one_mul,
      tilt,s.dot_add,s.dot_scale,hA,mul_zero,zero_add] at ht
    exact neg_eq_zero.mp ht.symm
  rw [s.axis_dot] at hz
  have hw : (s.w i:ℝ) ≠ 0 := by exact_mod_cast s.w_ne i
  exact Rat.cast_injective (α:=ℝ)
    ((mul_eq_zero.mp hz).resolve_right hw |>.trans (Rat.cast_zero.symm))

def linearProbe (x : Axis m r → A) : Vector m r ℚ →ₗ[ℚ] A where
  toFun z := ∑ i, (z i*s.w i) • x i
  map_add' z w := by simp only [Pi.add_apply,add_mul,add_smul,Finset.sum_add_distrib]
  map_smul' u z := by
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,mul_smul,Finset.smul_sum,RingHom.id_apply]

theorem probe_apply (x : Axis m r → A) (z : Vector m r ℚ) (f : A →ₐ[ℚ] ℝ) :
    s.dot (fun i => f (x i)) (castVec z) = f (s.linearProbe x z) := by
  change _ = f (∑ i, (z i*s.w i) • x i)
  rw [dot,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,Rat.smul_def,Rat.cast_mul,mul_comm]
  unfold castVec
  ring

end Shape

namespace Frames
variable {s : Shape m r} {D : Domain I A} (F : Frames s D)

def probe : Vector m r ℚ →ₗ[ℚ] A × A :=
  (s.linearProbe F.x).prod (s.linearProbe F.y)

theorem missed (z : Vector m r ℚ) (hz : F.probe z=0) (i : I) :
    action (s.turn (F.X i) (F.Y i)) (liftArray (firstTensor z))=0 := by
  have h0 : s.linearProbe F.x z =0 ∧ s.linearProbe F.y z=0 := Prod.mk.inj hz
  apply s.first_killed
  · change s.dot (fun j => D.val i (F.x j)) (castVec z) = 0
    rw [s.probe_apply,h0.1,map_zero]
  · change s.dot (fun j => D.val i (F.y j)) (castVec z) = 0
    rw [s.probe_apply,h0.2,map_zero]

theorem necessary (h : detect s D F) : enough m A := by
  intro ha
  have hi : Function.Injective F.probe := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro z hz
    exact s.first_none z ((h 1 (firstTensor z)).mp (F.missed _ hz))
  have hh := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_pi,cardinality,Module.finrank_prod] at hh
  have hh' := s.hi
  omega

end Frames

end Standard
end
end KSFinal
