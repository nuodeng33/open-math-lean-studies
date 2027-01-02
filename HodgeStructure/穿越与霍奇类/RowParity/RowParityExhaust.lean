import RowParityHalves

namespace RowParity

open Finset
open scoped Classical

variable {ι κ B : Type*} {f : ι → κ → B} {u : Finset ι} {s : Finset κ}


theorem only_two (h : Critical f u s) (hc : u.card = 2 ^ s.card)
    {j : κ} (hj : j ∈ s) {x y : ι} (hx : x ∈ u) (hy : y ∈ u) (he : f y j ≠ f x j)
    {z : ι} (hz : z ∈ u) (hne : f z j ≠ f x j) : f z j = f y j := by
  have hm : z ∈ u.filter (fun w => f w j ≠ f x j) := mem_filter.mpr ⟨hz,hne⟩
  rw [exhaust h hc hj hx hy he] at hm
  exact (mem_filter.mp hm).2

theorem two_values (h : Critical f u s) (hc : u.card = 2 ^ s.card)
    {j : κ} (hj : j ∈ s) : (u.image (fun x => f x j)).card = 2 := by
  have hp : 0 < u.card := by rw [hc]; exact Nat.pow_pos (by decide)
  obtain ⟨x,hx⟩ := card_pos.mp hp
  obtain ⟨y,hy,he,_⟩ := neighbor h hc hj hx
  have hset : u.image (fun z => f z j) = {f y j,f x j} := by
    ext b
    rw [mem_insert,mem_singleton,mem_image]
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact or_iff_not_imp_right.mpr fun hn => only_two h hc hj hx hy he hz hn
    · rintro (rfl|rfl)
      · exact ⟨y,hy,rfl⟩
      · exact ⟨x,hx,rfl⟩
  simp [hset,he]

end RowParity
