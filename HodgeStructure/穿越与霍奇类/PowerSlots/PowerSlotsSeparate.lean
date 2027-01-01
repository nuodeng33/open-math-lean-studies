import PowerSlotsScalar

namespace PowerSlots

variable {I J K : Type} [Field K] [DecidableEq I]

def cut (i : I) (j : J) (c : K) : Box I J K →ₗ[K] (I → K) where
  toFun z := z.1 - ray i j c z.2
  map_add' x y := by
    ext k
    simp [ray, Pi.single_apply]
    split <;> ring
  map_smul' r z := by
    ext k
    simp [ray, Pi.single_apply]
    split <;> ring

theorem cut_onto (i : I) (j : J) (c : K) : Function.Surjective (cut i j c) := by
  exact fun x => ⟨(x,0), by simp [cut,ray]⟩

theorem cut_kernel (i : I) (j : J) (c : K) (z : Box I J K) :
    cut i j c z = 0 ↔ z.1 = ray i j c z.2 := sub_eq_zero

theorem cuts_to_graph {i : I} {j : J} {c d : K}
    {T : Box I J K →ₗ[K] Box I J K}
    (h : ∀ z, cut i j c z = 0 → cut i j d (T z) = 0) :
    Keeps T (ray i j c) (ray i j d) :=
  fun y => (cut_kernel ..).mp (h (ray i j c y,y) ((cut_kernel ..).mpr rfl))

theorem distinct_scalar [CharZero K] [Fintype I]
    {T : Box I J K →ₗ[K] Box I J K} (h : Locked T)
    {c d : K} (hne : c ≠ d) (i : I) (j : J)
    (hd : Keeps T (ray i j c) (ray i j d)) :
    T = 0 := by
  obtain ⟨r,hr⟩ := graph_scalar h i j
  have he := congrFun (hd (fun _ => 1)) i
  rw [hr] at he
  have hu : r * c = d * r := by simpa [unit_value] using he
  have hz : r = 0 := by
    apply (mul_eq_zero.mp (show r * (c - d) = 0 by linear_combination hu)).resolve_right
    exact sub_ne_zero.mpr hne
  exact LinearMap.ext fun z => by simp [hr, hz]

end PowerSlots
