import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Tactic.Abel

namespace ColumnDisk
variable {M : Type*} [AddCommGroup M]
variable {d h v a : M →+ M}

theorem split_total
    (vert : ∀ x, v (h x) + h (v x) = x)
    (cross : ∀ x, a (h x) + h (a x) = 0)
    (total : ∀ x, d x = v x + a x) (x : M) :
    d (h x) + h (d x) = x := by
  rw [total,total,map_add]
  conv_rhs => rw [←add_zero x,←vert x,←cross x]
  abel

theorem undo
    (split : ∀ x, d (h x) + h (d x) = x)
    (sq : ∀ x, d (d x) = 0) (x : M) :
    d (h (d x)) = d x := by
  simpa [sq] using split (d x)

theorem reverse_split
    (split : ∀ x, d (h x) + h (d x) = x) (x : M) :
    h (d x) + d (h x) = x := by
  rw [add_comm,split]

theorem both
    (vert : ∀ x, v (h x) + h (v x) = x)
    (cross : ∀ x, a (h x) + h (a x) = 0)
    (total : ∀ x, d x = v x + a x)
    (sd : ∀ x, d (d x)=0) (sh : ∀ x, h (h x)=0) :
    (∀ x, h (d (h x)) = h x) ∧ (∀ x, d (h (d x)) = d x) := by
  have c := split_total vert cross total
  exact ⟨undo (reverse_split c) sh,undo c sd⟩

end ColumnDisk
