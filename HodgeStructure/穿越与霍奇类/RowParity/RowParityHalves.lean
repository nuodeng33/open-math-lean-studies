import RowParityUnique

namespace RowParity

open Finset
open scoped Classical

variable {ι κ B : Type*} {f : ι → κ → B} {u : Finset ι} {s : Finset κ}


theorem half_lower (h : Critical f u s) (hc : u.card = 2 ^ s.card)
    {j : κ} (hj : j ∈ s) {x : ι} (hx : x ∈ u) :
    u.card ≤ 2 * (u.filter fun z => f z j = f x j).card := by
  have he := size (critical_at h hc hj hx)
  have hz : s.card = (s.erase j).card + 1 := by
    rw [card_erase_of_mem hj]
    have hp := card_pos.mpr ⟨j,hj⟩
    omega
  rw [hc,hz,pow_succ]
  omega

theorem exhaust (h : Critical f u s) (hc : u.card = 2 ^ s.card)
    {j : κ} (hj : j ∈ s) {x y : ι} (hx : x ∈ u) (hy : y ∈ u) (he : f y j ≠ f x j) :
    u.filter (fun z => f z j ≠ f x j) = u.filter (fun z => f z j = f y j) := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨hz,hzj⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hz,fun e => he (hzj.symm.trans e)⟩
  · have ht := card_filter_add_card_filter_not (s := u) (fun z => f z j = f x j)
    have ha := half_lower h hc hj hx
    have hb := half_lower h hc hj hy
    simp only [Ne]
    omega

end RowParity
