import DiskCore
import Mathlib.Algebra.Group.Subgroup.Ker

namespace ColumnDisk
variable {M : Type*} [AddCommGroup M]
variable {d h v a : M →+ M}

def image_equiv
    (vert : ∀ x, v (h x) + h (v x) = x)
    (cross : ∀ x, a (h x) + h (a x) = 0)
    (total : ∀ x, d x = v x + a x)
    (sd : ∀ x, d (d x)=0) (sh : ∀ x, h (h x)=0) :
    h.range ≃+ d.range where
  toFun x := ⟨d x, (x : M), rfl⟩
  invFun y := ⟨h y, (y : M), rfl⟩
  left_inv x := by
    obtain ⟨u,hu⟩ := x.property
    apply Subtype.ext
    show h (d x.val) = x.val
    rw [← hu]
    exact (both vert cross total sd sh).1 u
  right_inv y := by
    obtain ⟨u,hu⟩ := y.property
    apply Subtype.ext
    show d (h y.val) = y.val
    rw [← hu]
    exact (both vert cross total sd sh).2 u
  map_add' x y := Subtype.ext (map_add d _ _)

end ColumnDisk
