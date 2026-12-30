import KSFinalGDomain

namespace KSFinal
noncomputable section
namespace Standard
open Filter Topology
variable {m r : ℕ}

variable {I A : Type} [CommRing A] [Algebra ℚ A]

namespace Chart
variable (t : Chart m A) (s : Shape m r) (D : Domain I A)


def left (h : ℚ) : Axis m r → A
  | none => t.alpha s h
  | some none => 0
  | some (some (.inl i)) => t.xi h i
  | some (some (.inr _)) => 0

def right (h : ℚ) : Axis m r → A
  | none => 0
  | some none => t.beta s h
  | some (some (.inl _)) => 0
  | some (some (.inr j)) => t.eta s h j

def rawX (h : ℚ) (i : I) := fun j => D.val i (t.left s h j)
def rawY (h : ℚ) (i : I) := fun j => D.val i (t.right s h j)
def leftDen (h : ℚ) := 1-h^2 • t.S s
def rightDen (h : ℚ) := 1-h^4 • t.T s

theorem left_den (h : ℚ) (i : I) :
    D.val i (t.leftDen s h) = 1 - (h:ℝ)^2 * D.val i (t.S s) := by
  simp [leftDen,Rat.smul_def]

theorem right_den (h : ℚ) (i : I) :
    D.val i (t.rightDen s h) = 1 - (h:ℝ)^4 * D.val i (t.T s) := by
  simp [rightDen,Rat.smul_def]

theorem raw_normX (h : ℚ) (i : I) :
    s.dot (t.rawX s D h i) (t.rawX s D h i) = (D.val i (t.leftDen s h))^2 := by
  have hx : ∑ k, D.val i (t.xi h k) * D.val i (t.xi h k) * (-(s.p k):ℝ) =
      (-(2*(h:ℝ))^2) * D.val i (t.S s) := by
    rw [S,map_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp [xi,Rat.smul_def]
    ring
  simp only [Shape.dot,Fintype.sum_option,Fintype.sum_sum_type,rawX,left,Shape.w,
    map_zero,zero_mul,Rat.cast_one,Rat.cast_neg,Finset.sum_const_zero,zero_add,add_zero,hx,
    mul_one]
  rw [left_den,alpha,map_add,map_one,map_smul,Rat.smul_def,Rat.cast_pow]
  ring

theorem raw_normY (h : ℚ) (i : I) :
    s.dot (t.rawY s D h i) (t.rawY s D h i) = (D.val i (t.rightDen s h))^2 := by
  have hy : ∑ k, D.val i (t.eta s h k) * D.val i (t.eta s h k) * (-(s.q k):ℝ) =
      (-(2*(h:ℝ)^2)^2) * D.val i (t.T s) := by
    rw [T,map_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp [eta,Rat.smul_def]
    ring
  simp only [Shape.dot,Fintype.sum_option,Fintype.sum_sum_type,rawY,right,Shape.w,
    map_zero,zero_mul,Rat.cast_one,Rat.cast_neg,Finset.sum_const_zero,zero_add,hy,
    mul_one]
  rw [right_den,beta,map_add,map_one,map_smul,Rat.smul_def,Rat.cast_pow]
  ring

theorem raw_perp (h : ℚ) (i : I) :
    s.dot (t.rawX s D h i) (t.rawY s D h i) = 0 := by
  simp [Shape.dot,Fintype.sum_option,Fintype.sum_sum_type,rawX,rawY,left,right]

theorem raw_turn (h : ℚ) (i : I) :
    s.turn (t.rawX s D h i) (t.rawY s D h i) =
    ∑ u, ∑ v, D.val i (t.xc s h u * t.yc s h v) • Shape.liftQ (s.rot (ia u) (ib v)) := by
  simp only [Shape.turn,Fintype.sum_option,Fintype.sum_sum_type,rawX,rawY,left,right,
    map_zero,zero_mul,mul_zero,zero_smul,Finset.sum_const_zero,zero_add,add_zero,
    xc,yc,Option.elim_none,Option.elim_some,ia,ib,map_mul]
  rfl

end Chart

end Standard
end
end KSFinal
