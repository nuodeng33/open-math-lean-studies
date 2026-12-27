module

public import StructureCompetition.PencilSelection.CenteredPair

/-!
# Propagation of the quartic center through the fourth gate

PAIR-OBSTRUCTION.md §1. For the surviving twelve and sixteen
prefixes, both operands of the third product use the second space.
At twelve the fourth factors have degrees four and eight.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {U V : Reg} {a k : ℕ} {τ : ℝ} {p : ℝ[X]}

theorem Peak.include (S : Peak U V a) : U ≤ V := by
  rw [S.last]
  exact le_sup_left

theorem Peak.self (S : Peak U V a) : S.gen ∈ V := by
  have h : S.gen ∈ augment U (S.p*S.q) := new_mem _ _
  exact Eq.mpr (congrArg (fun W : Reg => S.gen ∈ W) S.last) h

theorem Peak.extend (S : Peak U V a) (h : a < 4*k-1) (ht : S.gen ∈ alignedRows k τ) :
    V ≤ alignedRows k τ := by
  have he := augment_le (aligned_lower S.old h) ht
  rw [S.last]
  exact he

def FastFour.slope (S : FastFour V) := S.L.gen.coeff 3 / S.L.gen.coeff 4

theorem FastFour.second_aligned (S : FastFour V) (hl : S.L.height = 4) :
    S.second ≤ alignedRows 1 S.slope := by
  have hd : S.L.gen.natDegree = 4 := hl
  have hn : S.L.gen ≠ 0 := by intro e; simp [e] at hd
  have ht : S.L.gen.coeff 4 ≠ 0 := by
    rw [← hd,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hn
  refine S.L.extend (by decide) (aligned_iff.mpr ⟨hd.le,?_⟩)
  change S.L.gen.coeff 3 = ((1:ℕ):ℝ)*S.slope*S.L.gen.coeff 4
  rw [Nat.cast_one,one_mul,FastFour.slope,div_mul_cancel₀ _ ht]

theorem FastFour.third_aligned (S : FastFour V) (hh : S.H.height = 8) :
    S.third ≤ alignedRows 2 S.slope := by
  have hl := S.pattern.2.2.1 hh
  have hu := S.second_aligned hl
  refine S.H.extend (k := 2) (τ := S.slope) (by omega) ?_
  rw [Peak.gen]
  exact aligned_mul (i := 1) (j := 1) (τ := S.slope) (by decide) (by decide) (hu S.H.left) (hu S.H.right)

theorem FastFour.fourth_sixteen (S : FastFour V) (ht : S.T.height = 16) :
    V ≤ alignedRows 4 S.slope := by
  have hh := S.pattern.2.2.2.2 ht
  have hu := S.third_aligned hh
  refine S.T.extend (k := 4) (τ := S.slope) (by omega) ?_
  rw [Peak.gen]
  exact aligned_mul (i := 2) (j := 2) (τ := S.slope) (by decide) (by decide) (hu S.T.left) (hu S.T.right)

theorem FastFour.twelve_factors (S : FastFour V) (hh : S.H.height = 8) (ht : S.T.height = 12) :
    (S.T.p ∈ S.second ∧ S.T.p.natDegree = 4 ∧ S.T.q.natDegree = 8) ∨
    (S.T.q ∈ S.second ∧ S.T.q.natDegree = 4 ∧ S.T.p.natDegree = 8) := by
  have hl := S.pattern.2.2.1 hh
  have hs := S.T.sum
  rcases S.H.drop S.T.left with hp|hp
  · have h₁ := S.L.bound _ hp
    have h₂ := S.H.degrees S.T.right
    exact Or.inl ⟨hp,by omega,by omega⟩
  exact Or.inr ⟨(S.H.drop S.T.right).resolve_right (by omega),by omega,hp.trans hh⟩

theorem FastFour.fourth_twelve (S : FastFour V) (hh : S.H.height = 8) (ht : S.T.height = 12) :
    V ≤ alignedRows 3 S.slope := by
  have he := S.second_aligned (S.pattern.2.2.1 hh)
  have hu := S.third_aligned hh
  refine S.T.extend (k := 3) (τ := S.slope) (by omega) ?_
  rw [Peak.gen]
  rcases S.twelve_factors hh ht with h|h
  · exact aligned_mul (i := 1) (j := 2) (τ := S.slope) (by decide) (by decide) (he h.1) (hu S.T.right)
  exact aligned_mul (i := 2) (j := 1) (τ := S.slope) (by decide) (by decide) (hu S.T.left) (he h.1)

theorem FastFour.low4 (S : FastFour V) (hp : p ∈ V) (hd : p.natDegree = 4) :
    p ∈ alignedRows 1 S.slope := by
  obtain ⟨hl,he⟩ := S.quartic hp hd
  exact S.second_aligned hl he

theorem FastFour.low8 (S : FastFour V) (hp : p ∈ V) (hd : p.natDegree = 8) :
    p ∈ alignedRows 2 S.slope := by
  have ht := S.large
  have he := (S.T.drop hp).resolve_right (by omega)
  have hm := S.H.degrees he
  have hl := S.L.max
  exact S.third_aligned (by omega) he

end
end StructureCompetition.PencilSelection
