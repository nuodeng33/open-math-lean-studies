module

public import StructureCompetition.SevenMarks.SquareTests

/-!
# The two leading coefficients before and after cancellation

SEVEN-MARK-BOUND-CHECK.md §1. We record coefficients relative to
a prescribed degree, including the possibility that one or both of
the leading entries vanish.
-/

@[expose] public section
namespace StructureCompetition.SevenMarks
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open StructureCompetition.SignedGluing
open scoped Polynomial
noncomputable section

structure Leading (n : ℕ) (f : ℝ[X]) (x y : ℝ) : Prop where
  positive : 0 < n
  bound : f.natDegree ≤ n
  head : f.coeff n = x
  next : f.coeff (n-1) = y

variable {n m : ℕ} {f g : ℝ[X]} {x y u v : ℝ}

theorem next_mul (hn : 0 < n) (hm : 0 < m) (hf : f.natDegree ≤ n)
    (hg : g.natDegree ≤ m) :
    (f*g).coeff (n+m-1) =
      f.coeff n*g.coeff (m-1)+f.coeff (n-1)*g.coeff m := by
  let S : Finset (ℕ × ℕ) := {(n,m-1),(n-1,m)}
  have sub : S ⊆ Finset.antidiagonal (n+m-1) := by
    intro k hk
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl|rfl <;> rw [Finset.mem_antidiagonal] <;> dsimp <;> omega
  rw [coeff_mul,← Finset.sum_subset sub]
  · rw [show S = {(n,m-1),(n-1,m)} from rfl,Finset.sum_insert,Finset.sum_singleton]
    simp only [Finset.mem_singleton,Prod.mk.injEq]
    omega
  rintro ⟨a,b⟩ h k
  rw [Finset.mem_antidiagonal] at h
  simp only [S,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at k
  dsimp only at h ⊢
  by_cases ha : n < a
  · rw [coeff_eq_zero_of_natDegree_lt (hf.trans_lt ha),zero_mul]
  rw [coeff_eq_zero_of_natDegree_lt (hg.trans_lt (show m < b by omega)),mul_zero]

theorem Leading.mul (a : Leading n f x y) (b : Leading m g u v) :
    Leading (n+m) (f*g) (x*u) (x*v+y*u) := by
  refine ⟨Nat.add_pos_left a.positive _,natDegree_mul_le.trans
    (Nat.add_le_add a.bound b.bound),?_,?_⟩
  · rw [coeff_mul_add_eq_of_natDegree_le a.bound b.bound,a.head,b.head]
  rw [next_mul a.positive b.positive a.bound b.bound,a.head,a.next,b.head,b.next]

theorem Leading.add (a : Leading n f x y) (b : Leading n g u v) :
    Leading n (f+g) (x+u) (y+v) :=
  ⟨a.positive,(natDegree_add_le ..).trans (max_le a.bound b.bound),
    by rw [coeff_add,a.head,b.head],by rw [coeff_add,a.next,b.next]⟩

theorem Leading.sub (a : Leading n f x y) (b : Leading n g u v) :
    Leading n (f-g) (x-u) (y-v) :=
  ⟨a.positive,(natDegree_sub_le ..).trans (max_le a.bound b.bound),
    by rw [coeff_sub,a.head,b.head],by rw [coeff_sub,a.next,b.next]⟩

theorem Leading.scale (a : Leading n f x y) (r : ℝ) :
    Leading n (C r*f) (r*x) (r*y) :=
  ⟨a.positive,(natDegree_C_mul_le ..).trans a.bound,
    by rw [coeff_C_mul,a.head],by rw [coeff_C_mul,a.next]⟩

theorem Leading.square (a : Leading n f x y) :
    Leading (n+n) (f^2) (x^2) (2*x*y) := by
  rw [pow_two,pow_two,show 2*x*y=x*y+y*x by ring]
  exact a.mul a

end
end StructureCompetition.SevenMarks
