module

public import StructureCompetition.BinaryForms.ProjectiveEdges

/-! Package the sample intervals with their disjoint projective interiors. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d n j k : ℕ} {P : ℝ[X]} {S : Finset ℝ} {b : ℝ} {A : ℕ → ℂ}
variable {B : ℂ → ℂ} {a s t : ℝ}

structure PackedIntervals {ι : Type*} (D : ℕ) (T : Finset ι) (L : ι → ℝ) : Prop where
  positive : 0<D
  separate : ∀ i∈T, ∀ j∈T, ∀ s∈Ioo (L i) (L i+step D), ∀ t∈Ioo (L j) (L j+step D),
    cis s^2=cis t^2 → i=j

theorem tick_inside (hd : 0<d) (hn : 0<n) (hj : j<n)
    (hs : s∈Ioo (edgeTick d n a j) (edgeTick d n a j+step (d*n))) :
    s∈Ioo a (a+step d) := by
  have hm := (edge_order hd hn a).monotone
  rw [←edge_succ] at hs
  exact Ioo_subset_Ioo ((edge_start d n a).symm.trans_le (hm (Nat.zero_le j)))
    ((hm (Nat.succ_le_of_lt hj)).trans_eq (edge_end hd hn a)) hs

theorem tick_identical (hd : 0<d) (hn : 0<n)
    (hs : s∈Ioo (edgeTick d n a j) (edgeTick d n a j+step (d*n)))
    (ht : s∈Ioo (edgeTick d n a k) (edgeTick d n a k+step (d*n))) : j=k := by
  rw [←edge_succ] at hs ht
  have hm := (edge_order hd hn a).monotone
  exact le_antisymm
    (le_of_not_gt (fun hv => (ht.2.trans_le (hm (Nat.succ_le_of_lt hv))).not_ge hs.1.le))
    (le_of_not_gt (fun hv => (hs.2.trans_le (hm (Nat.succ_le_of_lt hv))).not_ge ht.1.le))

theorem CriticalFrame.grid (h : CriticalFrame d P b S)
    (hb : ClosedRatio d (diskPolynomial d A) B) (hn : 0<n)
    (a : ℝ × ℝ → ℝ) (φ : ℝ × ℝ → ℝ → ℝ)
    (he : ∀ u∈fullArcs d P b S, LiftedArc d B u.1 u.2 (a u) (φ u)) :
    PackedIntervals (d*n) (fullArcs d P b S ×ˢ Finset.range n)
      (fun z => edgeTick d n (a z.1) z.2) := by
  have hd := hb.data.positive
  refine ⟨Nat.mul_pos hd hn,?_⟩
  rintro ⟨u,j⟩ hu ⟨v,k⟩ hv s hs t ht hh
  obtain ⟨hu,hj⟩ := Finset.mem_product.mp hu
  obtain ⟨hv,hk⟩ := Finset.mem_product.mp hv
  obtain ⟨rfl,w,_,hx,hy⟩ := h.lifted_disjoint hb hu hv (he _ hu) (he _ hv)
    (tick_inside hd hn (Finset.mem_range.mp hj) hs)
    (tick_inside hd hn (Finset.mem_range.mp hk) ht) hh
  subst s t
  exact Prod.ext rfl (tick_identical hd hn hs ht)

end
end StructureCompetition.BinaryForms
