import KSFullDense
import Mathlib.Tactic.Linarith

namespace KSClifford.System
open Filter Topology

variable {I N : Type*} [Fintype N] [DecidableEq N] [Fintype I]
variable (F : System ℝ I N)

theorem dotLeft (x y z : I → ℝ) :
    F.dot (x-y) z = F.dot x z - F.dot y z := by
  rw [F.dot_swap (x-y),dot_s,F.dot_swap z x,F.dot_swap z y]

theorem dotMore (x y z : I → ℝ) :
    F.dot (x+y) z = F.dot x z + F.dot y z := by
  rw [F.dot_swap (x+y),dot_a,F.dot_swap z x,F.dot_swap z y]

theorem dotScale (x y : I → ℝ) (s : ℝ) :
    F.dot (s • x) y = s * F.dot x y := by
  rw [F.dot_swap (s • x),dot_m,F.dot_swap y x]

/-- The Gram form on an ordered list is positive definite. -/
def positiveTriple (x y z : I → ℝ) : Prop :=
  ∀ r s t : ℝ, (r ≠ 0 ∨ s ≠ 0 ∨ t ≠ 0) →
   0 < F.dot (r • x + s • y + t • z) (r • x + s • y + t • z)

noncomputable def gap (x y z : I → ℝ) := 1 - F.dot x z ^ 2 - F.dot y z ^ 2

theorem completeGram (x y z : I → ℝ) (ho : F.orthonormal x y) (hz : F.dot z z = 1)
    (r s t : ℝ) :
    F.dot (r • x + s • y + t • z) (r • x + s • y + t • z) =
    (r+t*F.dot x z)^2 + (s+t*F.dot y z)^2 + t^2*F.gap x y z := by
  have yx : F.dot y x = 0 := (F.dot_swap _ _).trans ho.2.2
  simp only [dot_a,dotMore,dotScale,dot_m,ho.1,ho.2.1,ho.2.2,hz,yx,gap]
  rw [F.dot_swap z x,F.dot_swap z y]
  ring

theorem gramPositive (x y z : I → ℝ) (ho : F.orthonormal x y) (hz : F.dot z z = 1)
    (h : 0 < F.gap x y z) : F.positiveTriple x y z := by
  intro r s t ht
  rw [F.completeGram _ _ _ ho hz]
  by_cases e : t = 0
  · subst t
    simp only [zero_mul,add_zero,ne_eq,not_true_eq_false,or_false] at ht ⊢
    rcases ht with h'|h'
    · nlinarith [sq_pos_of_ne_zero h',sq_nonneg s]
    · nlinarith [sq_pos_of_ne_zero h',sq_nonneg r]
  · exact add_pos_of_nonneg_of_pos (add_nonneg (sq_nonneg _) (sq_nonneg _))
       (mul_pos (sq_pos_of_ne_zero e) h)

theorem gramCycle (x y z : I → ℝ) (h : F.positiveTriple x y z) : F.positiveTriple z x y := by
  intro r s t hh
  have k := h s t r (by tauto)
  rw [show r • z + s • x + t • y = s • x + t • y + r • z by abel]
  exact k

theorem continuousGap {X : Type*} [TopologicalSpace X] {s : X} {f g h : X → I → ℝ}
    (hf : ContinuousAt f s) (hg : ContinuousAt g s) (hh : ContinuousAt h s) :
    ContinuousAt (fun t => F.gap (f t) (g t) (h t)) s := by
  have h1 := F.continuousDot hf hh
  have h2 := F.continuousDot hg hh
  unfold gap
  fun_prop

end KSClifford.System
