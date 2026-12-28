module

public import StructureCompetition.RealProjection.Guards

/-! Local sign tests suffice for one extension, including specialization to zero. -/
@[expose] public section
namespace StructureCompetition.RealProjection
open Polynomial Set Filter Topology
open scoped Polynomial
noncomputable section

open scoped Classical

variable {R : Type*} [CommRing R]
variable {x y w : R →+* ℝ} {a b c : ℝ} {q p : R[X]} {B D : Finset R[X]}

def Projects (B : Finset R[X]) :=
  ∃ S : Finset R, ∀ (x y : R →+* ℝ), Agrees S x y →
    ∀ a : ℝ, ∃ b, Match B x a y b

theorem Projects.mono (h : Projects B) (hd : D ⊆ B) : Projects D := by
  obtain ⟨S,hS⟩ := h
  refine ⟨S,?_⟩
  intro x y he a
  obtain ⟨b,hb⟩ := hS x y he a
  exact ⟨b,hb.mono hd⟩

lemma Agrees.mono {S T : Finset R} (h : Agrees S x y) (ht : T ⊆ S) :
    Agrees T x y := fun _ he => h _ (ht he)

lemma Extends.of_match (h : Match (insert p B) x a y b) : Extends B p x y a :=
  ⟨b,h.mono (Finset.subset_insert _ _),h p (Finset.mem_insert_self _ _)⟩

lemma Extends.match_of (h : Extends B p x y a) : ∃ b, Match (insert p B) x a y b := by
  obtain ⟨b,hb,he⟩ := h
  refine ⟨b,fun q hq => ?_⟩
  rcases Finset.mem_insert.mp hq with rfl|hq
  · exact he
  exact hb _ hq

lemma Agrees.top (h : Agrees (heads B) x y) : ∀ᶠ a in atTop, Match B x a y a := by
  unfold Match
  rw [Finset.eventually_all]
  exact fun _ hq => (h.leads hq).ends.1

lemma Agrees.bot (h : Agrees (heads B) x y) : ∀ᶠ a in atBot, Match B x a y a := by
  unfold Match
  rw [Finset.eventually_all]
  exact fun _ hq => (h.leads hq).ends.2

theorem extend_one (hp : 0 < p.natDegree) (hf : Full B) (hd : derivative p ∈ B)
    (hs : Projects (smaller p B)) : Projects (insert p B) := by
  obtain ⟨S,hS⟩ := hs
  refine ⟨S ∪ heads (insert p B),?_⟩
  intro x y h a
  have hm := hS x y (h.mono Finset.subset_union_left)
  have hl : Agrees (heads (insert p B)) x y := h.mono Finset.subset_union_right
  have hlp := (hl.leads (Finset.mem_insert_self p B)).initial
  apply Extends.match_of
  by_cases hx : x p.leadingCoeff = 0
  · obtain ⟨b,hb⟩ := hm a
    refine ⟨b,hb.mono (base_smaller _ _),?_⟩
    have he := hb (shorten p) (Finset.mem_insert_self _ _)
    simp only [value,shorten_map hx,shorten_map (hlp.zero.mp hx)] at he
    exact he
  have hz : (derivative p).map x ≠ 0 := by
    rw [← derivative_map,Ne,derivative_eq_zero,natDegree_map_of_leadingCoeff_ne_zero x hx]
    exact hp.ne'
  have hc : Control B p x y := by
    refine ⟨hf,hd,hz,?_,?_,?_,?_⟩
    · intro t
      obtain ⟨z,hh⟩ := hm t
      exact ⟨z,hh.mono (base_smaller _ _)⟩
    · intro t ht
      obtain ⟨z,hh⟩ := hm t
      have ht' : Agrees (heads B) x y := by
        apply hl.mono
        intro r hr
        obtain ⟨q,hq,e⟩ := Finset.mem_biUnion.mp hr
        exact Finset.mem_biUnion.mpr ⟨q,Finset.mem_insert_of_mem hq,e⟩
      exact ⟨z,hh.mono (base_smaller _ _),pivot_sign ht' hh ht⟩
    · exact hl.bot.mono fun _ hg => Extends.of_match hg
    exact hl.top.mono fun _ hg => Extends.of_match hg
  exact hc.lift a

end

end StructureCompetition.RealProjection
