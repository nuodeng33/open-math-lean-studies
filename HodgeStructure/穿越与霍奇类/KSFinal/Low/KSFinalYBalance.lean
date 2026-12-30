import KSFinalYExact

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



abbrev Index := KSFull.C
abbrev RealMat := KSFull.M ℝ

def pair (X Y : RealMat) := ∑ k, ∑ l, X l k * Y k l

theorem trace_pair (X Y : RealMat) : pair X Y=(Y*X).trace := by
  simp only [pair,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  rw [mul_comm]

def dual (G X : RealMat) := G.transpose * X + X * G

theorem invariant_pair (G X Y : RealMat) (h : dual G X = 0) :
    pair X (D₂ G Y)=0 := by
  rw [trace_pair,D₂,add_mul,Matrix.trace_add,mul_assoc G Y,Matrix.trace_mul_comm G,
    mul_assoc,mul_assoc,← Matrix.trace_add,← mul_add,add_comm _ (G.transpose*X)]
  change (Y * dual G X).trace=0
  rw [h,mul_zero,Matrix.trace_zero]

def slot (p : Packet) (i j : Index) : RealMat := Matrix.of fun k l => (p i j k l:ℝ)

def readSlot (p : Packet) (X : RealMat) : RealMat :=
  Matrix.of fun i j => pair X (slot p i j)

/-- The genuine action on all four coefficients, before selecting a
    multiplier or invoking any assumption about its response. -/
def invariant₄ (G : RealMat) (p : Packet) := ∀ i j k l,
  (∑ u, G i u*(p u j k l:ℝ)) + (∑ u, G j u*(p i u k l:ℝ))
    + D₂ G (slot p i j) k l = 0

theorem pair_add (X Y Z : RealMat) : pair X (Y+Z) = pair X Y + pair X Z := by
  simp only [pair,Matrix.add_apply,mul_add,Finset.sum_add_distrib]

theorem slot_one (G X : RealMat) (p : Packet) (i j : Index) :
    (G*readSlot p X) i j =
      pair X (Matrix.of fun k l => ∑ u, G i u*(p u j k l:ℝ)) := by
  simp only [readSlot,pair,slot,Matrix.mul_apply,Matrix.of_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  exact Finset.sum_congr rfl fun u _ => mul_left_comm _ _ _

theorem slot_two (G X : RealMat) (p : Packet) (i j : Index) :
    (readSlot p X*G.transpose) i j =
      pair X (Matrix.of fun k l => ∑ u, G j u*(p i u k l:ℝ)) := by
  simp only [readSlot,pair,slot,Matrix.mul_apply,Matrix.of_apply,Matrix.transpose_apply,
    Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  exact Finset.sum_congr rfl fun u _ => by ring

theorem balanced (G X : RealMat) (p : Packet) (h : invariant₄ G p) (hx : dual G X=0) :
    D₂ G (readSlot p X) = 0 := by
  ext i j
  have he : (Matrix.of fun k l => ∑ u, G i u*(p u j k l:ℝ)) +
      (Matrix.of fun k l => ∑ u, G j u*(p i u k l:ℝ)) + D₂ G (slot p i j) = 0 :=
    Matrix.ext fun k l => h i j k l
  have hh := congrArg (pair X) he
  rw [pair_add,pair_add,invariant_pair G X _ hx,add_zero,trace_pair X 0,zero_mul,
    Matrix.trace_zero] at hh
  rw [D₂,Matrix.add_apply,slot_one,slot_two,Matrix.zero_apply]
  exact hh

end Layer
end
end KSFinal
