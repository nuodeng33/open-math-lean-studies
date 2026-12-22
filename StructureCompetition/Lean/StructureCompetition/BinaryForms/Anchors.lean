module

public import StructureCompetition.BinaryForms.Classification

/-! Sign changes on nonzero-value anchors and the exact charge at a zero site. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {S : Finset ℝ} {u v : ℝ × ℝ} {f a : ℝ → ℝ}

theorem Gap.unique_right (hu : Gap S u) (hv : Gap S v) (he : u.2=v.2) : u=v := by
  apply hu.unique hv
  rcases lt_trichotomy u.1 v.1 with h|h|h
  · exact (hv.lt.not_ge (he.symm.trans_le (hu.next _ hv.left h))).elim
  · exact h
  exact (hu.lt.not_ge (he.trans_le (hv.next _ hu.left h))).elim

def zeroSites (S : Finset ℝ) (f : ℝ → ℝ) := S.filter (fun x => f x=0)

def opposed (S : Finset ℝ) (a f : ℝ → ℝ) :=
  (changes S a).filter (fun u => f u.1≠0 ∧ f u.2≠0)

theorem charge_sites (S : Finset ℝ) (a f : ℝ → ℝ) :
    (changes S a).card ≤ (opposed S a f).card+2*(zeroSites S f).card := by
  let G := changes S a
  let L := G.filter (fun u => f u.1=0)
  let R := G.filter (fun u => f u.2=0)
  have mem (u) (h : u∈G) : Gap S u := (change_mem.mp h).1
  have hl : L.card ≤ (zeroSites S f).card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro u hu
      obtain ⟨hg,he⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨(mem _ hg).left,he⟩
    intro u hu v hv
    exact (mem _ (Finset.mem_filter.mp hu).1).unique (mem _ (Finset.mem_filter.mp hv).1)
  have hr : R.card ≤ (zeroSites S f).card := by
    apply Finset.card_le_card_of_injOn Prod.snd
    · intro u hu
      obtain ⟨hg,he⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨(mem _ hg).right,he⟩
    intro u hu v hv
    exact (mem _ (Finset.mem_filter.mp hu).1).unique_right (mem _ (Finset.mem_filter.mp hv).1)
  have sub : G ⊆ opposed S a f ∪ (L∪R) := by
    intro u hu
    by_cases hx : f u.1=0
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu,hx⟩))
    by_cases hy : f u.2=0
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu,hy⟩))
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu,hx,hy⟩)
  refine (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans ?_)
  exact Nat.add_le_add_left ((Finset.card_union_le L R).trans (by omega)) _

theorem anchor_roots (hf : Continuous f)
    (h : ∀ s∈S, f s≠0 → 0<a s*f s) :
    ∃ T : Finset ℝ, Disjoint T S ∧ T.card=(opposed S a f).card ∧
      ∀ t∈T, f t=0 ∧ ∃ u∈opposed S a f, t∈Ioo u.1 u.2 := by
  refine gap_picks ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) ?_
  intro u hu
  obtain ⟨hg,h₁,h₂⟩ := Finset.mem_filter.mp hu
  obtain ⟨g,he⟩ := change_mem.mp hg
  exact zero_between hf g.lt (opposite_product (h _ g.left h₁) (h _ g.right h₂) he)

end
end StructureCompetition.BinaryForms
