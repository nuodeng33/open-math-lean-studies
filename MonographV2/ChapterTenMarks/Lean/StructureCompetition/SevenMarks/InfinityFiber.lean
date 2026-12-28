module

public import StructureCompetition.SevenMarks.Marking

/-!
# A controlled fiber at infinity has at most one marking

SEVEN-MARK-BOUND-CHECK.md §1. Any nonzero kernel direction gives
both an infinite line of markings and a nonzero vertical tangent.
-/

@[expose] public section
namespace StructureCompetition.SevenMarks
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open StructureCompetition.SignedGluing
open scoped Polynomial
noncomputable section

def shift (z d : Quad) (t : ℝ) : Quad :=
  ⟨z.a+t*d.a,z.b+t*d.b,z.c+t*d.c,z.d+t*d.d⟩

def diff (z w : Quad) : Quad := ⟨z.a-w.a,z.b-w.b,z.c-w.c,z.d-w.d⟩

theorem shift_tangent (s : Axes) (w z d : Quad) (t : ℝ) :
    tangent s w (shift z d t) = tangent s w z+t • tangent s w d := by
  funext i
  fin_cases i <;> simp [tangent,cross,rowsVector,polar,shift] <;> ring

theorem diff_tangent (s : Axes) (w z d : Quad) :
    tangent s w (diff z d) = tangent s w z-tangent s w d := by
  funext i
  fin_cases i <;> simp [tangent,cross,rowsVector,polar,diff] <;> ring

theorem shift_injective {d : Quad} (h : d ≠ origin) (z : Quad) :
    Function.Injective (shift z d) := by
  intro a b he
  simp only [shift,Quad.mk.injEq,add_right_inj] at he
  by_contra hn
  have f (x : ℝ) (hx : a*x = b*x) : x = 0 :=
    by_contra fun hu => hn (mul_right_cancel₀ hu hx)
  exact h (quad_equal (f _ he.1) (f _ he.2.1) (f _ he.2.2.1) (f _ he.2.2.2))

variable {y : Curve} {U : Set Marking} {z d : Quad}

theorem Curve.infinity_kernel (hu : y.controlled U) (hz : (none,z) ∈ U)
    (hd : tangent y.axes y.W d = 0) : d = origin := by
  rcases hu.2 with hf|hr
  · have hm : y.step = tangent y.axes y.W z := hu.1 hz
    by_contra hn
    apply Set.infinite_of_injective_forall_mem
      (f:=fun t : ℝ => (none,shift z d t)) _ _ hf
    · intro a b h
      exact shift_injective hn z (congrArg Prod.snd h)
    intro t
    change y.step = tangent _ _ _
    rw [shift_tangent,hd,smul_zero,add_zero,hm]
  have hs : rigid y.axes y.W (y.base-Q y.axes z) := (hr hz).2
  exact hs.kernel hd

theorem Curve.infinity_unique (hu : y.controlled U)
    (hz : (none,z) ∈ U) (hd : (none,d) ∈ U) : z = d := by
  have hm : y.step = tangent y.axes y.W z := hu.1 hz
  have hn : y.step = tangent y.axes y.W d := hu.1 hd
  have h : tangent y.axes y.W (diff z d) = 0 := by
    rw [diff_tangent,← hm,← hn,sub_self]
  have he := Curve.infinity_kernel hu hz h
  simp only [diff,origin,Quad.mk.injEq,sub_eq_zero] at he
  exact quad_equal he.1 he.2.1 he.2.2.1 he.2.2.2

end
end StructureCompetition.SevenMarks
