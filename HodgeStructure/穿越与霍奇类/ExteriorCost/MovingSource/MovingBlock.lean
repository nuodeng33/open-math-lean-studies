import MovingPeak
import Mathlib.Analysis.Matrix.Normed

noncomputable section

namespace MovingSource

open Module Filter Topology

open scoped Matrix Matrix.Norms.Elementwise

variable {I N : Type*} [Fintype N]

abbrev Blocks (I N : Type*) := I → Matrix N N ℂ

def turn : Blocks I N →ₗ[ℂ] Blocks I N →ₗ[ℂ] Blocks I N :=
  LinearMap.mk₂ ℂ (fun (g x : Blocks I N) i => g i * x i)
    (by intro a b c; funext i; simp [add_mul])
    (by intro a b c; funext i; simp [smul_mul_assoc])
    (by intro a b c; funext i; simp [mul_add])
    (by intro a b c; funext i; simp [mul_smul_comm])

def symm : Blocks I N →ₗ[ℂ] Blocks I N :=
  { toFun x i := x i + (x i)ᵀ
    map_add' x y := by funext i; simp [add_add_add_comm]
    map_smul' c x := by funext i; simp [smul_add] }

def test : Blocks I N →ₗ[ℂ] Blocks I N →ₗ[ℂ] Blocks I N :=
  LinearMap.mk₂ ℂ (fun g x => symm (turn g x))
    (by intro a b c; simp)
    (by intro a b c; simp)
    (by intro a b c; simp)
    (by intro a b c; simp)

theorem test_val (g x : Blocks I N) (i : I) :
    test g x i = g i * x i + (g i * x i)ᵀ := rfl

theorem turn_val (g x : Blocks I N) (i : I) :
    turn g x i = g i * x i := rfl

theorem test_mul (x g h : Blocks I N) :
    test (h*g) x = test h (turn g x) := by
  funext i
  simp only [test_val,turn_val, Pi.mul_apply, Matrix.mul_assoc]

variable [Fintype I]

theorem turn_regular [DecidableEq N] {g : Blocks I N} (hg : Function.Injective (turn g)) :
    ∃ k : Blocks I N, g*k=1 ∧ k*g=1 := by
  obtain ⟨k,hk⟩ := LinearMap.injective_iff_surjective.mp hg 1
  have hr : g*k=1 := hk
  refine ⟨k,hr,hg ?_⟩
  change g*(k*g)=g*1
  rw [← mul_assoc,hr,one_mul,mul_one]

theorem turn_blocks [DecidableEq N] {g : Blocks I N} (hg : Function.Injective (turn g))
    (x : Blocks I N) (i : I) (hx : x i≠0) : turn g x i≠0 := by
  obtain ⟨k,_,hk⟩ := turn_regular hg
  intro h
  apply hx
  have ht : k i*g i=1 := congrFun hk i
  rw [← one_mul (x i),← ht,mul_assoc,← turn_val,h,mul_zero]

end MovingSource
