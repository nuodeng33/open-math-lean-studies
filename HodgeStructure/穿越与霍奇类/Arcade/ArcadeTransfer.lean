import ArcadeFrame
namespace AbelSurface

variable {V : Type*} [AddCommGroup V]

theorem part_test (D : Frame V) (f : V →+ ℚ) (h : tested D f)
    (x : V) : whole (f (D.part x)) := by
  choose g hg using fun i => h i _ (D.cut i) (D.unit i)
  refine ⟨∑ i, (D.y x i)*g i,?_⟩
  simp only [Frame.part,map_sum,map_zsmul,hg,Int.cast_sum,Int.cast_mul,zsmul_eq_mul]

theorem through_frame (D : Frame V) (f : V →+ ℚ) (h : tested D f)
    (x : V) (a : D.a x = 0) : whole (f x) := by
  have hy := kernel_test D f h (x-D.part x) (by rw [map_sub,a,in_cut,sub_self])
    (by rw [map_sub,projected,sub_self])
  have hx := closed_add hy (part_test D f h x)
  rwa [map_sub,sub_add_cancel] at hx

theorem equal_inputs (D E : Frame V)
    (joint : ∀ r s : ℤ, ∃ v, D.a v = r ∧ E.a v = s)
    (f : V →+ ℚ) (h : tested D f) (k : tested E f)
    (x : V) : whole (f x) :=
  two_cuts _ _ joint f (through_frame D f h) (through_frame E f k) x

end AbelSurface
