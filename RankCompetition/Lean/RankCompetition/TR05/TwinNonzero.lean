module

public import RankCompetition.TR05.TwinCombine

/-!
Choose the generic data with every coordinate of the three base
vectors nonzero. No nonvanishing condition is imposed on velocity.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Twin

open RankCompetition.TR05.Group
variable {A B C D I J L : Type}

def Clean (z : ArrayData A B C D) (d : D) :=
  (∀ a, (z.1 d).1.1 a ≠ 0) ∧ (∀ b, (z.1 d).2.1 b ≠ 0) ∧
    (∀ c, (z.2 d c).2 ≠ 0)

variable [Fintype A] [Fintype B] [Fintype C] [Fintype D]

theorem clean : General (fun z : ArrayData A B C D => ∀ d, Clean z d) := by
  let f (z : ArrayData A B C D) := ∏ d, ((∏ a, (z.1 d).1.1 a) *
    (∏ b, (z.1 d).2.1 b) * ∏ c, (z.2 d c).2)
  have hp : IsPoly f := by
    apply poly_product univ (z:=fun d (z : ArrayData A B C D) =>
      (∏ a, (z.1 d).1.1 a) * (∏ b, (z.1 d).2.1 b) * ∏ c, (z.2 d c).2)
    intro d _
    refine IsPoly.mul (IsPoly.mul ?_ ?_) ?_
    · exact poly_product univ (z:=fun a (z : ArrayData A B C D) => (z.1 d).1.1 a)
        fun a _ => .linear (show ArrayData A B C D →ₗ[ℝ] ℝ from
          {toFun := fun z => (z.1 d).1.1 a, map_add' := by intros; rfl,
            map_smul' := by intros; rfl})
    · exact poly_product univ (z:=fun b (z : ArrayData A B C D) => (z.1 d).2.1 b)
        fun b _ => .linear (show ArrayData A B C D →ₗ[ℝ] ℝ from
          {toFun := fun z => (z.1 d).2.1 b, map_add' := by intros; rfl,
            map_smul' := by intros; rfl})
    exact poly_product univ (z:=fun c (z : ArrayData A B C D) => (z.2 d c).2)
      fun c _ => .linear (show ArrayData A B C D →ₗ[ℝ] ℝ from
        {toFun := fun z => (z.2 d c).2, map_add' := by intros; rfl,
          map_smul' := by intros; rfl})
  refine ⟨_,hp,⟨1,by simp [f]⟩,fun z hz => ?_⟩
  simpa only [f,prod_ne_zero_iff,mem_univ,forall_const,mul_ne_zero_iff,and_assoc,Clean] using hz

end RankCompetition.TR05.Twin
