module

public import StructureCompetition.BinaryForms.Sweep

/-! Linear gaps among finitely many real sites and distinct witnesses in any chosen collection of open gaps. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {S : Finset ℝ} {u v : ℝ × ℝ} {x y : ℝ}

structure Gap (S : Finset ℝ) (u : ℝ × ℝ) : Prop where
  left : u.1∈S
  right : u.2∈S
  lt : u.1<u.2
  next : ∀ x∈S, u.1<x → u.2≤x

open Classical in
def gaps (S : Finset ℝ) := (S ×ˢ S).filter (Gap S)

theorem gap_mem : u∈gaps S ↔ Gap S u := by
  classical
  rw [gaps,Finset.mem_filter,and_iff_right_of_imp]
  exact fun h => Finset.mem_product.mpr ⟨h.left,h.right⟩

theorem Gap.outside (h : Gap S u) (hx : x∈Ioo u.1 u.2) : x∉S :=
  fun hn => hx.2.not_ge (h.next _ hn hx.1)

theorem Gap.unique (hu : Gap S u) (hv : Gap S v) (he : u.1=v.1) : u=v := by
  exact Prod.ext he (le_antisymm (hu.next _ hv.right (he.trans_lt hv.lt))
    (hv.next _ hu.right (he.symm.trans_lt hu.lt)))

theorem Gap.separate (hu : Gap S u) (hv : Gap S v) (hx : x∈Ioo u.1 u.2)
    (hy : x∈Ioo v.1 v.2) : u=v := by
  apply hu.unique hv
  rcases lt_trichotomy u.1 v.1 with h|h|h
  · exact ((hx.2.trans_le (hu.next _ hv.left h)).not_ge hy.1.le).elim
  · exact h
  exact ((hy.2.trans_le (hv.next _ hu.left h)).not_ge hx.1.le).elim

theorem next_gap (hx : x∈S) (hy : y∈S) (h : x<y) : ∃ v, Gap S (x,v) := by
  let T := S.filter (fun z => x<z)
  have hn : T.Nonempty := ⟨y,Finset.mem_filter.mpr ⟨hy,h⟩⟩
  obtain ⟨hv,hl⟩ := Finset.mem_filter.mp (T.min'_mem hn)
  exact ⟨_,hx,hv,hl,fun z hz he => T.min'_le z (Finset.mem_filter.mpr ⟨hz,he⟩)⟩

theorem gap_card (S : Finset ℝ) : (gaps S).card=S.card-1 := by
  by_cases hn : S.Nonempty
  · have he : (gaps S).card=(S.erase (S.max' hn)).card := by
      apply Finset.card_bij (fun u _ => u.1)
      · intro u hu
        have g := gap_mem.mp hu
        exact Finset.mem_erase.mpr ⟨(g.lt.trans_le (S.le_max' _ g.right)).ne,g.left⟩
      · intro u hu v hv eq
        exact (gap_mem.mp hu).unique (gap_mem.mp hv) eq
      intro x hx
      obtain ⟨v,hv⟩ := next_gap (Finset.mem_of_mem_erase hx) (S.max'_mem hn)
        (S.lt_max'_of_mem_erase_max' hn hx)
      exact ⟨(x,v),gap_mem.mpr hv,rfl⟩
    exact he.trans (Finset.card_erase_of_mem (S.max'_mem hn))
  rw [Finset.not_nonempty_iff_eq_empty.mp hn]
  simp [gaps]

theorem gap_picks {G : Finset (ℝ × ℝ)} {p : ℝ → Prop} (hg : G⊆gaps S)
    (h : ∀ u∈G, ∃ t∈Ioo u.1 u.2, p t) :
    ∃ T : Finset ℝ, Disjoint T S ∧ T.card=G.card ∧
      ∀ t∈T, p t ∧ ∃ u∈G, t∈Ioo u.1 u.2 := by
  choose! z hz hp using h
  have hu (u) (hs : u∈G) := gap_mem.mp (hg hs)
  refine ⟨G.image z,Finset.disjoint_left.mpr ?_,Finset.card_image_of_injOn ?_,?_⟩
  · intro x hx
    obtain ⟨u,hs,rfl⟩ := Finset.mem_image.mp hx
    exact (hu u hs).outside (hz u hs)
  · intro u hs v ht he
    exact (hu u hs).separate (hu v ht) (hz u hs) (he.symm ▸ hz v ht)
  intro x hx
  obtain ⟨u,hs,rfl⟩ := Finset.mem_image.mp hx
  exact ⟨hp u hs,u,hs,hz u hs⟩

end
end StructureCompetition.BinaryForms
