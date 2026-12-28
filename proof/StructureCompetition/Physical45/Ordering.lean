module

public import StructureCompetition.Physical45.CountFactors

/-! NIL-PHYSICAL-44. Move the four nilpotent intercept coordinates and the ordered root gap to the front of the common boxes. -/
@[expose] public section
namespace StructureCompetition.Physical45
open Polynomial IsolatedGaps Transition45 Marks45
open scoped Polynomial
noncomputable section

def arrange (x : Normal) : Chart :=
  (fun i => x.2.2 ⟨i.val,Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right 11 23)⟩,
    ![x.1 0,x.2.2 11,x.2.2 12,x.2.2 13,x.2.2 14,x.2.2 15,x.2.2 16,
      x.1 1,x.1 2,x.1 3,x.2.2 17,x.2.2 18,x.2.2 19],
    fun i => x.2.2 ⟨20+i.val,Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt 20) (Nat.le_add_right 33 1)⟩,x.2.2 33,x.2.1)

def rearrange (v : Chart) : Normal :=
  (![v.2.1 0,v.2.1 7,v.2.1 8,v.2.1 9],v.2.2.2.2,
    ![v.1 0,v.1 1,v.1 2,v.1 3,v.1 4,v.1 5,v.1 6,v.1 7,v.1 8,v.1 9,v.1 10,
      v.2.1 1,v.2.1 2,v.2.1 3,v.2.1 4,v.2.1 5,v.2.1 6,v.2.1 10,v.2.1 11,v.2.1 12,
      v.2.2.1 0,v.2.2.1 1,v.2.2.1 2,v.2.2.1 3,v.2.2.1 4,v.2.2.1 5,v.2.2.1 6,
      v.2.2.1 7,v.2.2.1 8,v.2.2.1 9,v.2.2.1 10,v.2.2.1 11,v.2.2.1 12,v.2.2.2.1])

theorem arrange_rearrange (v : Chart) : arrange (rearrange v) = v := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl rfl)))
  all_goals funext i;fin_cases i <;> rfl

theorem rearrange_arrange (x : Normal) : rearrange (arrange x) = x := by
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  all_goals funext i;fin_cases i <;> rfl

def ordering : Normal ≃ₗ[ℝ] Chart where
  toFun := arrange
  invFun := rearrange
  left_inv := rearrange_arrange
  right_inv := arrange_rearrange
  map_add' _ _ := by
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    funext i;fin_cases i <;> rfl
  map_smul' _ _ := by
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    funext i;fin_cases i <;> rfl

end
end StructureCompetition.Physical45
