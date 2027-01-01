import DiskCore
import Mathlib.Algebra.Group.Subgroup.Defs

namespace ColumnDisk
variable {M : Type*} [AddCommGroup M]

structure Filter (d : M →+ M) where
  sq : ∀ x, d (d x)=0
  F : ℕ → AddSubgroup M
  start : ∀ x, x ∈ F 0
  decr : ∀ {i j : ℕ}, i≤j → ∀ {x}, x ∈ F j → x ∈ F i
  exact_grade : ∀ i (x : M), x ∈ F i → d x ∈ F (i+1) →
      ∃ y, y ∈ F i ∧ x - d y ∈ F (i+1)

variable {d : M →+ M}
theorem raise_one (c : Filter d) (i : ℕ) {x : M}
    (hx : x ∈ c.F i) (hd : d x ∈ c.F (i+1)) :
    ∃ z, z ∈ c.F (i+1) ∧ d z = d x := by
  obtain ⟨y,_,hy⟩ := c.exact_grade i x hx hd
  exact ⟨x-d y,hy,by rw [map_sub,c.sq,sub_zero]⟩

theorem strict (c : Filter d) (j : ℕ) {x : M}
    (hd : d x ∈ c.F j) :
    ∃ y, y ∈ c.F j ∧ d y = d x := by
  induction j with
  | zero => exact ⟨x, c.start x,rfl⟩
  | succ j ih =>
    obtain ⟨z,hz,he⟩ := ih (c.decr (Nat.le_succ _) hd)
    obtain ⟨t,ht,hu⟩ := raise_one c j hz (he.symm ▸ hd)
    exact ⟨t,ht,hu.trans he⟩

theorem raise_cycles (c : Filter d) (i : ℕ) {x : M}
    (hx : x ∈ c.F i) (hd : d x ∈ c.F (i+1)) :
    ∃ z, z ∈ c.F i ∧ d z = 0 ∧ x - z ∈ c.F (i+1) := by
  obtain ⟨y,hy,he⟩ := strict c _ hd
  exact ⟨x-y,(c.F _).sub_mem hx (c.decr (Nat.le_succ _) hy),
    by rw [map_sub,he,sub_self],by simpa using hy⟩

end ColumnDisk
