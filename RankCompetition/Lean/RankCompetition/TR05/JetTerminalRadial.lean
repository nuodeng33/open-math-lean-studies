module

public import RankCompetition.TR05.JetTerminalDifference

/-!
Partial summation of each axis and summation along the paired shift preserve the span of the radial columns.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Terminal
open Circuit Polynomial RankCompetition.TR05.Group
variable {I A B : Type} {N u k L a b d r : ℕ}
variable {V : Type} [AddCommGroup V]
def bandSum (D : ℕ → ℕ → V) (n : ℕ) := ∑ i ∈ range (n+1), D i (n-i)

theorem sum_left {D U : ℕ → ℕ → V}
    (h₀ : ∀ j, U 0 j = D 0 j)
    (h₁ : ∀ i j, U (i+1) j = D (i+1) j + U i j) (n : ℕ) :
    bandSum U (n+1) = bandSum D (n+1) + bandSum U n := by
  unfold bandSum
  rw [sum_range_succ',sum_range_succ' (fun i => D i (n+1-i))]
  simp only [h₁,Nat.add_sub_add_right,sum_add_distrib,h₀]
  abel

theorem sum_right {D U : ℕ → ℕ → V}
    (h₀ : ∀ i, U i 0 = D i 0)
    (h₁ : ∀ i j, U i (j+1) = D i (j+1) + U i j) (n : ℕ) :
    bandSum U (n+1) = bandSum D (n+1) + bandSum U n := by
  have he (i) (hi : i ∈ range (n+1)) : U i (n+1-i) = D i (n+1-i) + U i (n-i) := by
    have := mem_range.mp hi
    rw [show n+1-i = n-i+1 by omega,h₁]
  unfold bandSum
  rw [sum_range_succ,sum_range_succ (fun i => D i (n+1-i)),sum_congr rfl he,sum_add_distrib]
  rw [Nat.sub_self,h₀]
  abel

def halfCell (z : Seed A B) (i j : ℕ) := outer (upto (dx z) i) (dy z j)
variable (z : Seed A B)

theorem half_step (n : ℕ) :
    bandSum (halfCell z) (n+1) = line z (n+1) + bandSum (halfCell z) n := by
  have he : line z (n+1) = bandSum (rawCell z) (n+1) := convolution ..
  rw [he]
  exact sum_left (fun j => by simp [halfCell,rawCell,upto_zero]) (fun i j => by
    funext a;simp [halfCell,rawCell,outer,upto_succ,add_mul,add_comm]) n

theorem main_step (n : ℕ) : bandSum (mainCell z) (n+1) =
    bandSum (halfCell z) (n+1) + bandSum (mainCell z) n :=
  sum_right (fun i => by simp [mainCell,halfCell,upto_zero]) (fun i j => by
    funext a;simp [mainCell,halfCell,outer,upto_succ,mul_add,add_comm]) n

theorem last_step (n : ℕ) :
    bandSum (lastCell z) (n+2) = line z (n+2) + bandSum (lastCell z) n := by
  have he : line z (n+2) = bandSum (rawCell z) (n+2) := convolution ..
  rw [he]
  unfold bandSum
  rw [sum_range_succ',sum_range_succ' (fun i => rawCell z i (n+2-i))]
  have ha (i) (hi : i ∈ range (n+1)) :
      lastCell z (i+1) (n+2-(i+1)) =
      rawCell z (i+1) (n+2-(i+1)) + lastCell z i (n-i) := by
    have := mem_range.mp hi
    rw [show n+2-(i+1)=n-i+1 by omega,lastCell]
  rw [sum_range_succ, sum_range_succ (fun i => rawCell z (i+1) (n+2-(i+1))),
    sum_congr rfl ha,sum_add_distrib]
  rw [show n+2-(n+1+1)=0 by omega,lastCell,lastCell]
  abel

end Terminal

end RankCompetition.TR05.Jet
