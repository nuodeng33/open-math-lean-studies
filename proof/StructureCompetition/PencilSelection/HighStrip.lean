module

public import StructureCompetition.PencilSelection.SerialPair

/-!
# A common high part for two twelves or two sixteen-plus-eight products

PAIR-OBSTRUCTION.md §1. A single degree-24 vector spans all
high rows above degree twenty. When the fourth peak is twelve,
the remainder bound improves to twelve plus the third peak.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

abbrev belowRow (n : ℕ) : Reg := degreeLE ℝ (↑n)
abbrev highStrip (n : ℕ) (t : ℝ[X]) : Reg := augment (belowRow n) t

variable {U V : Reg} {n m : ℕ} {t p q : ℝ[X]}

theorem below_iff : p ∈ belowRow n ↔ p.natDegree ≤ n :=
  mem_degreeLE.trans natDegree_le_iff_degree_le.symm

theorem below_subset (h : bounded V n) : V ≤ belowRow n :=
  fun _ hp => below_iff.mpr (h _ hp)

theorem highStrip_le (hm : n ≤ m) : highStrip n t ≤ highStrip m t :=
  sup_le_sup_right (degreeLE_mono (by exact_mod_cast hm)) _

theorem highStrip_of {s a b : ℝ[X]} {c d : ℝ} (hx : p = a + C c*t) (hy : q = b + C d*s)
    (ha : a.natDegree+q.natDegree ≤ n) (hb : t.natDegree+b.natDegree ≤ n) :
    p*q ∈ highStrip n (t*s) := by
  have hu : a*q ∈ belowRow n := below_iff.mpr (natDegree_mul_le.trans ha)
  have hv : t*b ∈ belowRow n := below_iff.mpr (natDegree_mul_le.trans hb)
  refine mem_augment.mpr ⟨_,(belowRow n).add_mem hu (mul_C_mem c hv),c*d,?_⟩
  rw [smul_eq_C_mul,map_mul,hx,hy]
  ring

theorem Peak.part (S : Peak U V n) (hp : p ∈ V) :
    ∃ a ∈ U, ∃ c : ℝ, p = a + C c*S.gen := by
  rw [S.last] at hp
  obtain ⟨a,ha,c,hc⟩ := mem_augment.mp hp
  rw [smul_eq_C_mul] at hc
  exact ⟨a,ha,c,hc.symm⟩

theorem Peak.strip_square (S : Peak U V n) (hp : p ∈ V) (hq : q ∈ V) :
    p*q ∈ highStrip (S.height+n) (S.gen*S.gen) := by
  obtain ⟨a,ha,c,hc⟩ := S.part hp
  obtain ⟨b,hb,d,hd⟩ := S.part hq
  exact highStrip_of hc hd
    ((Nat.add_le_add (S.old _ ha) (S.bound _ hq)).trans_eq (Nat.add_comm _ _))
    (Nat.add_le_add_left (S.old _ hb) S.height)

theorem FastFour.strip_sixteen (S : FastFour V) (ht : S.T.height = 16)
    (hp : p ∈ V) (hq : q ∈ V) (hd : q.natDegree = 8) :
    p*q ∈ highStrip 20 (S.T.gen*S.H.gen) := by
  have h₁ := S.pattern
  have h₂ := h₁.2.2.2.2 ht
  have h₃ := h₁.2.2.1 h₂
  obtain ⟨a,ha,c,hc⟩ := S.T.part hp
  obtain ⟨b,hb,d,hb'⟩ := S.H.part ((S.T.drop hq).resolve_right (by omega))
  apply highStrip_of hc hb'
  · have := S.H.bound _ ha
    omega
  have := S.L.bound _ hb
  change S.T.height + b.natDegree ≤ 20
  omega

theorem FastFour.sixteen_shape (S : FastFour V) (ht : S.T.height = 16)
    (hp : p ∈ V) (hq : q ∈ V) (hd : (p*q).natDegree = 24) :
    p*q ∈ highStrip 20 (S.T.gen*S.H.gen) := by
  rcases S.product hp hq (by omega) hd.le with h|⟨_,h|⟨_,h⟩⟩
  · exact False.elim (by have := h.1; omega)
  · exact False.elim (by have := h.1; omega)
  rcases h with h|h
  · exact S.strip_sixteen ht hp hq h.2
  rw [mul_comm p q]
  exact S.strip_sixteen ht hq hp h.1

end
end StructureCompetition.PencilSelection
