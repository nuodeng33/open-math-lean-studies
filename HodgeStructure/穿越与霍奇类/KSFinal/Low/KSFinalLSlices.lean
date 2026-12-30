import KSFinalCubicPoint

namespace KSFinal
noncomputable section
namespace Low
open KSFull KSFinal.Actual KSFinal.Quartic KSFinal.Budget Forms KSClifford KSClifford.System

variable {d : ℚ} {I : Type} {K : I → IntermediateField ℚ ℝ}
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)


abbrev Ix := KSFull.C

def slab (k l : Ix) : Packet →ₗ[ℚ] QMat where
  toFun p := Matrix.of fun i j => p i j k l
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem slab_val (p : Packet) (i j k l : Ix) : slab k l p i j = p i j k l := rfl

theorem ext_slab {p q : Packet} (h : ∀ k l, slab k l p = slab k l q) : p=q := by
  funext i j k l
  exact congrArg (fun z : QMat => z i j) (h k l)

def rev : Packet →ₗ[ℚ] Packet where
  toFun p := fun i j k l => p k l i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rev_val (p : Packet) (i j k l : Ix) : rev p i j k l = p k l i j := rfl

theorem rev_twice (p : Packet) : rev (rev p) = p := rfl

def row (A : QMat) : Packet →ₗ[ℚ] Packet where
  toFun p := fun i j k l => D₂ A (slab k l p) i j
  map_add' p q := by
    funext i j k l
    change D₂ A (slab k l (p+q)) i j = _
    rw [map_add,D₂,mul_add,add_mul,add_add_add_comm]
    rfl
  map_smul' t p := by
    funext i j k l
    change D₂ A (slab k l (t • p)) i j = _
    rw [map_smul,D₂,mul_smul_comm,smul_mul_assoc,← smul_add]
    rfl

theorem slab_row (p : Packet) (A : QMat) (k l : Ix) :
    slab k l (row A p) = D₂ A (slab k l p) := rfl

theorem row_val (p : Packet) (A : QMat) (i j k l : Ix) :
    row A p i j k l =
      (∑ u, A i u * p u j k l) + (∑ u, A j u * p i u k l) := by
  change D₂ A (slab k l p) i j = _
  simp only [D₂,Matrix.add_apply,Matrix.mul_apply,Matrix.transpose_apply,slab_val]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  rw [mul_comm]

theorem rev_rotation (p : Packet) (A : QMat) (k l : Ix) :
    slab k l (rev (row A p)) =
      (∑ u, A k u • slab u l (rev p)) + (∑ u, A l u • slab k u (rev p)) := by
  ext i j
  simp only [Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    slab_val,rev_val,row_val]

theorem row_swap (p : Packet) (A B : QMat) :
    row B (rev (row A p)) = rev (row A (rev (row B (rev p)))) := by
  apply ext_slab
  intro k l
  rw [slab_row,rev_rotation,rev_rotation,rev_twice]
  simp only [slab_row,D₂,Finset.mul_sum,Finset.sum_mul,smul_mul_assoc,
    mul_smul_comm,smul_add,Finset.sum_add_distrib,mul_add,add_mul]
  abel

theorem row_comm (p : Packet) {A B : QMat} (h : A*B=B*A) :
    row A (row B p) = row B (row A p) := by
  apply ext_slab
  intro k l
  have hh := congrArg Matrix.transpose h
  rw [Matrix.transpose_mul,Matrix.transpose_mul] at hh
  rw [slab_row,slab_row,slab_row,slab_row,D₂,D₂,D₂,D₂]
  simp only [mul_add,add_mul,← mul_assoc,h]
  rw [mul_assoc _ B.transpose A.transpose,hh,← mul_assoc]
  abel

/-- Derivative on all four slots. -/
def fixed (A : QMat) (p : Packet) := rev (row A p) = -row A p

def symmetric (p : Packet) := rev p=p

def alternating (p : Packet) := ∀ i j k l,
  p j i k l = -p i j k l ∧ p i k j l = -p i j k l ∧ p i l j k = p i j k l

end Low
end
end KSFinal
