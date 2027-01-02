import RowParityCut

namespace RowParity

open Finset
open scoped Classical

variable {ι κ B : Type*} {f : ι → κ → B} {u : Finset ι} {s : Finset κ}


theorem insert_pair {x y : ι} (hx : x ∈ u) (hy : y ∈ u) (hneq : y ≠ x)
    (e : Agrees f s y (f x)) (hp : Paired f ((u.erase x).erase y) s) :
    Paired f u s := by
  obtain ⟨p,hp⟩ := hp
  let r := fun z => if z = x then y else if z = y then x else p z
  have rx : r x = y := by simp [r]
  have ry : r y = x := by simp [r, hneq]
  refine ⟨r, fun z hz => ?_⟩
  by_cases hzx : z = x
  · subst z
    rw [rx,ry]
    exact ⟨hy,rfl,hneq,e⟩
  by_cases hzy : z = y
  · subst z
    rw [ry,rx]
    exact ⟨hx,rfl,hneq.symm,fun j hj => (e j hj).symm⟩
  obtain ⟨hm,hp2,hpn,hpa⟩ := hp z (mem_erase.mpr ⟨hzy, mem_erase.mpr ⟨hzx,hz⟩⟩)
  obtain ⟨hpy,hpx'⟩ := mem_erase.mp hm
  obtain ⟨hpx,hpu⟩ := mem_erase.mp hpx'
  have rz : r z = p z := by simp [r,hzx,hzy]
  have rp : r (p z) = p (p z) := by simp [r,hpx,hpy]
  rw [rz,rp]
  exact ⟨hpu,hp2,hpn,hpa⟩

end RowParity
