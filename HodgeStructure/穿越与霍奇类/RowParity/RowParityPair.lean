import RowParityInsert

namespace RowParity

open Finset
open scoped Classical

variable {ι κ B : Type*} {f : ι → κ → B} {u : Finset ι} {s : Finset κ}


theorem good_iff_paired : Good f u s ↔ Paired f u s := by
  induction u using Finset.strongInductionOn with
  | _ u ih =>
    by_cases hu : u.Nonempty
    · obtain ⟨x,hx⟩ := hu
      constructor
      · intro h
        obtain ⟨y,hy,hne,e⟩ := partner h hx
        exact insert_pair hx hy hne e ((ih _ (cut_lt hx y)).mp ((cut_good hx hy hne e).mpr h))
      · rintro ⟨p,hp⟩
        obtain ⟨hy,_,hne,e⟩ := hp x hx
        exact (cut_good hx hy hne e).mp ((ih _ (cut_lt hx (p x))).mpr (cut_pair hp hx))
    · rw [not_nonempty_iff_eq_empty.mp hu]
      exact ⟨fun _ => ⟨id, by simp⟩, fun _ a => by simp [cell]⟩

theorem paired_subset {t : Finset κ} (h : Paired f u s) (ht : t ⊆ s) : Paired f u t := by
  obtain ⟨p,hp⟩ := h
  refine ⟨p, fun x hx => ?_⟩
  obtain ⟨ha,hb,hc,he⟩ := hp x hx
  exact ⟨ha,hb,hc,fun j hj => he j (ht hj)⟩

theorem good_subset {t : Finset κ} (h : Good f u s) (ht : t ⊆ s) : Good f u t :=
  good_iff_paired.mpr (paired_subset (good_iff_paired.mp h) ht)

end RowParity
