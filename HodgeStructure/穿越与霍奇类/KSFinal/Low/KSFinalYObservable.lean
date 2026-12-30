import KSFinalYTarget

namespace KSFinal
noncomputable section
namespace Layer
open Criterion
open Forms

local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)

open KSFull KSFinal.Actual KSFinal.Quartic KSFinal.Budget
variable {d : ℚ} {I : Type} {K : I → IntermediateField ℚ ℝ}
    (F : FamilyData K d)

open KSClifford.System



abbrev R4 := Fourth ℝ Index

def delta (G : RealMat) (ω : R4) (i j k l : Index) :=
  (∑ t, G i t * ω t j k l) + (∑ t, G j t * ω i t k l) +
  ((∑ t, G k t * ω i j t l) + (∑ t, G l t * ω i j k t))

theorem inv_iff (G : RealMat) (p : Packet) :
    invariant₄ G p ↔ ∀ i j k l, delta G (fun a b c e => (p a b c e:ℝ)) i j k l=0 := by
  have h (i j k l) : D₂ G (slot p i j) k l =
      (∑ t, G k t * (p i j t l : ℝ)) + (∑ t, G l t * (p i j k t : ℝ)) := by
    simp only [slot,D₂,Matrix.add_apply,Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro u _
    rw [mul_comm]
  simp only [invariant₄,h,delta]

theorem sum4 (G : RealMat) (a : ℝ) (p : R4) (b : ℝ) (q : R4)
    (i j k l : Index) :
    delta G (fun i j k l => a*p i j k l + b*q i j k l) i j k l =
      a*delta G p i j k l + b*delta G q i j k l := by
  simp only [delta,mul_add,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  ring

def join₂ (A B : RealMat) : R4 := fun i j k l => A i j * B k l

theorem join₂_delta (G P Q : RealMat) (i j k l : Index) :
    delta G (join₂ P Q) i j k l = D₂ G P i j * Q k l + P i j * D₂ G Q k l := by
  simp only [D₂,Matrix.add_apply,Matrix.mul_apply,Matrix.transpose_apply,delta,join₂,
    mul_add,add_mul,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  ring

theorem square_delta (G P : RealMat) (i j k l : Index) :
    delta G (KSClifford.sq4 P) i j k l =
      delta G (join₂ P P) i j k l - delta G (join₂ P P) i k j l +
      delta G (join₂ P P) i l j k := by
  simp only [delta,KSClifford.sq4,join₂,mul_add,mul_sub,Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  abel

theorem delta_sum (G : RealMat) (A : KSFull.Axis → R4) (c : KSFull.Axis → ℝ)
    (i j k l : Index) :
    delta G (fun i j k l => ∑ r, c r * A r i j k l) i j k l =
      ∑ r, c r * delta G (A r) i j k l := by
  simp only [delta,mul_add,Finset.mul_sum,Finset.sum_add_distrib]
  have hh (x : Index) (f : KSFull.Axis → Index → ℝ) :
      (∑ t, ∑ r, G x t * (c r * f r t)) = ∑ r, ∑ t, c r * (G x t * f r t) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => mul_left_comm _ _ _
  exact congrArg₂ (·+·)
    (congrArg₂ (·+·) (hh i (fun r t => A r t j k l)) (hh j (fun r t => A r i t k l)))
    (congrArg₂ (·+·) (hh k (fun r t => A r i j t l)) (hh l (fun r t => A r i j k t)))

end Layer
end
end KSFinal
