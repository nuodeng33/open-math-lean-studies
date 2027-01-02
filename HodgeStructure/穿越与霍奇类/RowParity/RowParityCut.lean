import RowParityPartner

namespace RowParity

open Finset
open scoped Classical

variable {ι κ B : Type*} {f : ι → κ → B} {u : Finset ι} {s : Finset κ}


theorem cut_pair {p : ι → ι} {x : ι}
    (h : ∀ z ∈ u, p z ∈ u ∧ p (p z) = z ∧ p z ≠ z ∧ Agrees f s (p z) (f z))
    (hx : x ∈ u) :
    Paired f ((u.erase x).erase (p x)) s := by
  refine ⟨p, fun z hz => ?_⟩
  obtain ⟨hzp, hz'⟩ := mem_erase.mp hz
  obtain ⟨hzx, hzu⟩ := mem_erase.mp hz'
  obtain ⟨hp, h2, h3, h4⟩ := h z hzu
  refine ⟨mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_,hp⟩⟩, h2, h3, h4⟩
  · exact fun he => hzx (h2.symm.trans ((congrArg p he).trans (h x hx).2.1))
  · exact fun he => hzp (h2.symm.trans (congrArg p he))

end RowParity
