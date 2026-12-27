module

public import StructureCompetition.Marks45.Ordinary

/-!
# Recovering every ordered entry from the symmetric chart

NIL-SECANT-44-CHECK.md §1. The last two entries are p < q in the
ordered chart. The first position may be zero, as may the second.
No ordering is imposed on the two input lines within a product.
-/

@[expose] public section
namespace StructureCompetition.Marks45
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

abbrev Ordered := Eleven × Thirteen × Thirteen × ℝ × ℝ

def ascending (d : Ordered) := d.2.2.2.1 < d.2.2.2.2

def forget (d : Ordered) : Chart :=
  let p := d.2.2.2.1
  let q := d.2.2.2.2
  let b := readAffine p q (d.2.1,d.2.2.1)
  (d.1,b.1,b.2,p+q,p*q)

def ordered (z : Chart) : Ordered :=
  (z.1,interpolate z (minus z),interpolate z (plus z),minus z,plus z)

theorem forget_disc (d : Ordered) :
    discriminant (forget d) = (d.2.2.2.2-d.2.2.2.1)^2 := by
  simp only [discriminant,forget]
  ring

theorem forget_positive {d : Ordered} (h : ascending d) : 0 < discriminant (forget d) := by
  rw [forget_disc]
  exact sq_pos_of_ne_zero (sub_ne_zero.mpr (ne_of_gt h))

theorem ordered_ascending {z : Chart} (h : 0 < discriminant z) : ascending (ordered z) :=
  position_order h

theorem forget_ordered {z : Chart} (h : 0 < discriminant z) : forget (ordered z) = z := by
  simp only [forget,ordered,restore_entries (position_order h).ne,add_comm (minus z),
    position_sum,mul_comm (minus z),position_product h.le]

theorem selected_positions {d : Ordered} (h : ascending d) :
    minus (forget d) = d.2.2.2.1 ∧ plus (forget d) = d.2.2.2.2 := by
  have hp : 0 ≤ d.2.2.2.2-d.2.2.2.1 := sub_nonneg.mpr (le_of_lt h)
  rw [minus,plus,forget_disc,Real.sqrt_sq hp]
  simp only [forget]
  constructor <;> ring

theorem ordered_forget {d : Ordered} (h : ascending d) : ordered (forget d) = d := by
  obtain ⟨hp,hq⟩ := selected_positions h
  rw [ordered,hp,hq]
  have he := evaluate_read (ne_of_lt h) (d.2.1,d.2.2.1)
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  exact Prod.ext rfl (Prod.ext h₁ (Prod.ext h₂ rfl))

def orderedEquiv : {d : Ordered // ascending d} ≃ {z : Chart // 0 < discriminant z} where
  toFun d := ⟨forget d.val,forget_positive d.property⟩
  invFun z := ⟨ordered z.val,ordered_ascending z.property⟩
  left_inv d := Subtype.ext (ordered_forget d.property)
  right_inv z := Subtype.ext (forget_ordered z.property)

end
end StructureCompetition.Marks45
