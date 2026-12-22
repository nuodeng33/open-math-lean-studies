module

public import StructureCompetition.PencilSelection.PrefixCenter

/-!
# Centered remainders in the surviving direct patterns

PAIR-OBSTRUCTION.md §1. After removing the single potential
24-degree column all contributions have the required subleading
row at twenty. Neither order of the final two gates is fixed.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {V : Reg} {p q : ℝ[X]} {τ : ℝ}

theorem aligned_strip_of {t u a b : ℝ[X]} {c d : ℝ}
    (hp : p = a+C c*t) (hq : q = b+C d*u)
    (ha : a*q ∈ alignedRows 5 τ) (hb : t*b ∈ alignedRows 5 τ) :
    p*q ∈ augment (alignedRows 5 τ) (t*u) := by
  refine mem_augment.mpr ⟨_,(alignedRows 5 τ).add_mem ha (mul_C_mem c hb),c*d,?_⟩
  rw [smul_eq_C_mul,map_mul,hp,hq]
  ring

theorem FastFour.square_twelve (S : FastFour V) (hh : S.H.height = 8)
    (ht : S.T.height = 12) (hp : p ∈ V) (hq : q ∈ V) :
    p*q ∈ augment (alignedRows 5 S.slope) (S.T.gen*S.T.gen) := by
  obtain ⟨a,ha,c,hc⟩ := S.T.part hp
  obtain ⟨b,hb,d,hd⟩ := S.T.part hq
  have hu := S.third_aligned hh
  have hv := S.fourth_twelve hh ht
  exact aligned_strip_of hc hd
    (aligned_mul (i := 2) (j := 3) (by decide) (by decide) (hu ha) (hv hq))
    (aligned_mul (i := 3) (j := 2) (by decide) (by decide) (hv S.T.self) (hu hb))

theorem FastFour.aligned_sixteen (S : FastFour V) (ht : S.T.height = 16)
    (hp : p ∈ V) (hq : q ∈ V) (hd : q.natDegree = 8) :
    p*q ∈ augment (alignedRows 5 S.slope) (S.T.gen*S.H.gen) := by
  obtain ⟨a,ha,c,hc⟩ := S.T.part hp
  obtain ⟨b,hb,d,hb'⟩ := S.H.part ((S.T.drop hq).resolve_right (by omega))
  have hh := S.pattern.2.2.2.2 ht
  have hu := S.third_aligned hh
  have he := S.second_aligned (S.pattern.2.2.1 hh)
  have hv := S.fourth_sixteen ht
  have hx := aligned_mul (i := 2) (j := 2) (by decide) (by decide) (hu ha) (S.low8 hq hd)
  exact aligned_strip_of hc hb' (aligned_mono (i := 4) (j := 5) (by decide) hx)
    (aligned_mul (i := 4) (j := 1) (by decide) (by decide) (hv S.T.self) (he hb))

theorem FastFour.aligned_twenty (S : FastFour V) (ht : S.T.height ≠ 10)
    (hp : p ∈ V) (hq : q ∈ V) (hd : (p*q).natDegree = 20) :
    p*q ∈ alignedRows 5 S.slope := by
  rcases S.product hp hq hd.ge (by omega) with ⟨_,h⟩|h
  · rcases h with h|⟨h,hh,he⟩|⟨h,he⟩
    · exact False.elim (ht h.1)
    · have hv := S.fourth_twelve hh h
      rcases he with he|he
      · exact aligned_mul (i := 3) (j := 2) (by decide) (by decide) (hv hp) (S.low8 hq he.2)
      exact aligned_mul (i := 2) (j := 3) (by decide) (by decide) (S.low8 hp he.1) (hv hq)
    have hv := S.fourth_sixteen h
    rcases he with he|he
    · exact aligned_mul (i := 4) (j := 1) (by decide) (by decide) (hv hp) (S.low4 hq he.2)
    exact aligned_mul (i := 1) (j := 4) (by decide) (by decide) (S.low4 hp he.1) (hv hq)
  exact False.elim (by have := h.1; omega)

theorem FastFour.sixteen_output (S : FastFour V) (ht : S.T.height = 16)
    (hp : p ∈ V) (hq : q ∈ V) (hl : 20 ≤ (p*q).natDegree) (hu : (p*q).natDegree ≤ 24) :
    p*q ∈ augment (alignedRows 5 S.slope) (S.T.gen*S.H.gen) := by
  rcases S.product hp hq hl hu with h|⟨_,h|⟨_,h⟩⟩
  · exact old_mem (S.aligned_twenty (by omega) hp hq h.1)
  · exact False.elim (by have := h.1; omega)
  rcases h with h|h
  · exact S.aligned_sixteen ht hp hq h.2
  rw [mul_comm p q]
  exact S.aligned_sixteen ht hq hp h.1

end
end StructureCompetition.PencilSelection
