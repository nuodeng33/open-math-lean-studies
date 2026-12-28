module

public import StructureCompetition.Angular.Adaptive

/-! Intervals between consecutive members of a finite set of angles. -/

@[expose] public section

namespace StructureCompetition.Angular
open Filter Topology Set
noncomputable section

open Real

def neighboring (S : Set ℝ) := {q : ℝ × ℝ | q.1∈S ∧ q.2∈S ∧ q.1<q.2 ∧
  ∀ x∈Ioo q.1 q.2, x∉S}

variable {S : Set ℝ} {a b t : ℝ}

theorem neighbors_finite (hs : S.Finite) : Finite (neighboring S) :=
  ((hs.prod hs).subset (fun _ h => ⟨h.1,h.2.1⟩ : neighboring S ⊆ S ×ˢ S)).to_subtype

theorem neighbors_match {p q : ℝ × ℝ} (hp : p∈neighboring S) (hq : q∈neighboring S)
    (ht : t∈Ioo p.1 p.2) (hu : t∈Ioo q.1 q.2) : p=q := by
  have h₁ : p.1=q.1 := by
    rcases lt_trichotomy p.1 q.1 with hl|he|hl
    · exact (hp.2.2.2 _ ⟨hl,hu.1.trans ht.2⟩ hq.1).elim
    · exact he
    exact (hq.2.2.2 _ ⟨hl,ht.1.trans hu.2⟩ hp.1).elim
  have h₂ : p.2=q.2 := by
    rcases lt_trichotomy p.2 q.2 with hl|he|hl
    · exact (hq.2.2.2 _ ⟨hu.1.trans ht.2,hl⟩ hp.2.1).elim
    · exact he
    exact (hp.2.2.2 _ ⟨ht.1.trans hu.2,hl⟩ hq.2.1).elim
  exact Prod.ext h₁ h₂

theorem find_neighbors (hs : S.Finite) (ha : a∈S) (hb : b∈S) (ht : t∈Ioo a b) (hn : t∉S) :
    ∃ q∈neighboring S, t∈Ioo q.1 q.2 := by
  let U := hs.toFinset.filter (fun x => x<t)
  let V := hs.toFinset.filter (fun x => t<x)
  have hu : U.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨hs.mem_toFinset.mpr ha,ht.1⟩⟩
  have hv : V.Nonempty := ⟨b,Finset.mem_filter.mpr ⟨hs.mem_toFinset.mpr hb,ht.2⟩⟩
  obtain ⟨hx,hl⟩ := Finset.mem_filter.mp (U.max'_mem hu)
  obtain ⟨hy,hr⟩ := Finset.mem_filter.mp (V.min'_mem hv)
  refine ⟨(U.max' hu,V.min' hv),⟨hs.mem_toFinset.mp hx,hs.mem_toFinset.mp hy,hl.trans hr,?_⟩,
    hl,hr⟩
  intro x h he
  rcases lt_trichotomy x t with hl|rfl|hr
  · exact h.1.not_ge (U.le_max' x (Finset.mem_filter.mpr ⟨hs.mem_toFinset.mpr he,hl⟩))
  · exact hn he
  exact h.2.not_ge (V.min'_le x (Finset.mem_filter.mpr ⟨hs.mem_toFinset.mpr he,hr⟩))

end
end StructureCompetition.Angular
