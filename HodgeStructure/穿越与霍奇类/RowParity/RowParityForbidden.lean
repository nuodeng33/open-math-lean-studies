import RowParityFamily

namespace RowParity

open Finset
open scoped Classical

universe v
variable {κ : Type v} [Fintype κ] {K : Finset κ → Prop}

theorem universal (h : Hereditary K) (s : Finset κ) :
    Paired (bits (forbiddenList K)) univ s ↔ K s := by
  rw [family_iff (minimal_list _)]
  constructor
  · intro hp
    by_contra he
    obtain ⟨b,hb,hc⟩ := contains_miss he
    exact hp b (in_forbidden.mpr hc) hb
  · exact fun hs b hb hbs => (in_forbidden.mp hb).1 (h s hs b hbs)

theorem universal_rows (h : Hereditary K) :
    ∃ (ι : Type v) (_inst : Fintype ι) (f : ι → κ → Bool),
      Fintype.card ι = (∑ b ∈ forbiddenList K, 2 ^ b.card) ∧
      ∀ s, Paired f univ s ↔ K s :=
  ⟨BlockRows (forbiddenList K),inferInstance,bits _,row_count _,universal h⟩

end RowParity
