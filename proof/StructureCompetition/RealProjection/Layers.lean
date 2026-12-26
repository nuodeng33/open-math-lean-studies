module

public import StructureCompetition.RealProjection.Extension

/-! A finite derivative closure introduces no new positive-degree polynomial of maximal degree. -/
@[expose] public section
namespace StructureCompetition.RealProjection
open Polynomial Set Filter Topology
open scoped Polynomial
noncomputable section

open scoped Classical

variable {R : Type*} [CommRing R]

def jets (p : R[X]) := (Finset.range (p.natDegree+1)).image (fun i => derivative^[i] p)

def pad (S : Finset R[X]) := insert 0 (S.biUnion jets)

def Below (S : Finset R[X]) (d : ℕ) := ∀ p ∈ S, p.natDegree ≤ d

def layer (S : Finset R[X]) (d : ℕ) := S.filter fun q => q.natDegree = d

variable {S : Finset R[X]} {p : R[X]} {d : ℕ}

lemma subset_pad (S : Finset R[X]) : S ⊆ pad S := by
  intro p hp
  exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨p,hp,
    Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (Nat.succ_pos _),rfl⟩⟩)

lemma pad_full (S : Finset R[X]) : Full (pad S) := by
  intro p hp
  rcases Finset.mem_insert.mp hp with e|h
  · rw [e,derivative_zero]; exact Finset.mem_insert_self _ _
  obtain ⟨q,hq,hh⟩ := Finset.mem_biUnion.mp h
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hh
  rw [← Function.iterate_succ_apply' (derivative : R[X] → R[X]) i q]
  by_cases ht : q.natDegree < i+1
  · rw [iterate_derivative_eq_zero ht]; exact Finset.mem_insert_self _ _
  exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨q,hq,
    Finset.mem_image.mpr ⟨i+1,Finset.mem_range.mpr (by omega),rfl⟩⟩)

lemma Below.pad (h : Below S d) : Below (RealProjection.pad S) d := by
  intro p hp
  rcases Finset.mem_insert.mp hp with rfl|he
  · rw [natDegree_zero]; exact Nat.zero_le _
  obtain ⟨q,hq,hh⟩ := Finset.mem_biUnion.mp he
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hh
  exact (natDegree_iterate_derivative _ _).trans ((Nat.sub_le _ _).trans (h _ hq))

lemma pad_layer (h : Below S d) (hd : 0 < d) : layer (pad S) d ⊆ layer S d := by
  intro p hp
  obtain ⟨hm,he⟩ := Finset.mem_filter.mp hp
  refine Finset.mem_filter.mpr ⟨?_,he⟩
  rcases Finset.mem_insert.mp hm with rfl|hg
  · rw [natDegree_zero] at he; omega
  obtain ⟨q,hq,hh⟩ := Finset.mem_biUnion.mp hg
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hh
  have hi : i = 0 := by
    have h1 := (natDegree_iterate_derivative q i)
    have h2 := h q hq
    omega
  subst i
  exact hq

lemma full_erase (hf : Full S) (hb : Below S p.natDegree) (hp : 0 < p.natDegree) :
    Full (S.erase p) := by
  intro q hq
  have h := (Finset.mem_erase.mp hq).2
  have he := natDegree_derivative_le q
  have hi := hb q h
  refine Finset.mem_erase.mpr ⟨fun e => ?_,hf q h⟩
  rw [e] at he
  omega
lemma below_smaller (h : Below S p.natDegree) (hp : 0 < p.natDegree) :
    Below (smaller p S) p.natDegree := by
  intro q hq
  rcases Finset.mem_insert.mp hq with rfl|ht
  · exact (shorten_lt hp).le
  rcases Finset.mem_union.mp ht with he|he
  · exact h q he
  exact (residue_lt hp h he).le

lemma layer_smaller (h : Below S p.natDegree) (hp : 0 < p.natDegree) :
    layer (smaller p S) p.natDegree ⊆ layer S p.natDegree := by
  intro q hq
  obtain ⟨hm,he⟩ := Finset.mem_filter.mp hq
  rcases Finset.mem_insert.mp hm with rfl|ht
  · exact ((shorten_lt hp).ne he).elim
  rcases Finset.mem_union.mp ht with hq|hq
  · exact Finset.mem_filter.mpr ⟨hq,he⟩
  exact ((residue_lt hp h hq).ne he).elim

end

end StructureCompetition.RealProjection
