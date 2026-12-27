module

public import RankCompetition.NR01.GaleTenSide

/-!
# Local source and terminal indices in a simplex packet
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Ten

open Slice Gon

theorem packet_erase {I : Type} {S : Finset I} {j k : I} :
    j ∈ S.erase k ↔ j ≠ k ∧ j ∈ S := mem_erase

theorem packet_T {I : Type} [Fintype I] {W : Submodule ℝ (I → ℝ)} {c : I → ℝ}
    {P : Packet W c} {k : I} : k ∈ P.T ↔ k ∈ P.U ∧ k ∉ P.L := mem_sdiff

namespace Scene

variable {n : ℕ} [NeZero n] (C : Scene n) {x y : C.Pt} {i j k : Label}

abbrev Cell := Packet C.p.dir C.c

variable {P : C.Cell} {l : Label} {a : Fin n}

def Ready (P : C.Cell) :=
  ∀ i ∈ P.L, P.v i ∈ C.marked ∧ C.Stable (P.v i) ∧ (C.lost (P.v i)).card ≤ 1

def out (P : C.Cell) (i k : Label) := C.pivot (P.v i) k

def Complete (P : C.Cell) (k : Label) := ∀ i ∈ P.L, C.out P i k ∈ C.marked

def src (P : C.Cell) (i : Label) := C.tag (P.v i)

def dst (P : C.Cell) (i k : Label) := C.tag (C.out P i k)

def indices (P : C.Cell) : Finset (Fin n) := P.L.image (C.src P)

def Emits (P : C.Cell) (i k : Label) (a : Fin n) := ∃ z, C.Ray (P.v i) k a z

theorem initial (hi : i ∈ P.L) (hk : k ∈ P.T) : k ∈ active (P.v i).val :=
  mem_active.mpr (P.v_T hi hk)

theorem launch (h : C.Ready P) (hi : i ∈ P.L) (hk : k ∈ P.T)
    (hv : C.out P i k ∈ C.marked) : C.Emits P i k (C.dst P i k) :=
  ⟨_,C.marked_ray (h _ hi).1 (C.initial hi hk) hv⟩

theorem fixed_target (h : C.Emits P i k a) (hv : C.out P i k ∈ C.marked) :
    C.dst P i k = a := by
  obtain ⟨_,hz⟩ := h
  exact hz.exactTag hv

theorem source_ne (hi : i ∈ P.L) (hj : j ∈ P.L) (he : i ≠ j) : P.v i ≠ P.v j := by
  intro h
  have hz := P.v_zero hj (P.subset hi) he
  rw [← h] at hz
  exact (P.v_pos hi).ne' hz

theorem src_inj (h : C.Ready P) : Set.InjOn (C.src P) (↑P.L : Set Label) := by
  intro i hi j hj he
  by_contra hn
  exact C.source_ne hi hj hn (C.tag_inj (h _ hi).1 (h _ hj).1 he)

theorem inside (hi : i ∈ P.L) : C.src P i ∈ C.indices P := mem_image_of_mem _ hi

theorem card_indices (h : C.Ready P) : (C.indices P).card = P.L.card :=
  card_image_of_injOn (C.src_inj h)

theorem same_cell (hi : i ∈ P.L) (hj : j ∈ P.L) (hne : j ≠ i) :
    C.pivot (P.v i) j = P.v j := by
  apply Eq.symm
  refine C.pivot_unique (mem_active.mpr (P.v_zero hi (P.subset hj) hne))
    (fun hz => (P.v_pos hj).ne' (mem_active.mp hz)) ?_
  intro k hk he
  rw [P.act _ hi] at hk
  exact mem_active.mpr (P.v_zero hj (packet_erase.mp hk).2 he)

theorem out_pos (hi : i ∈ P.L) (hk : k ∈ P.T) : i ∉ active (C.out P i k).val := by
  intro he
  apply P.full k hk (C.out P i k)
  intro j hj
  obtain ⟨hjk,hju⟩ := packet_erase.mp hj
  by_cases h : j = i
  · exact h.symm ▸ he
  exact C.keep (C.initial hi hk) (mem_active.mpr (P.v_zero hi hju h)) hjk

theorem out_ne (hi : i ∈ P.L) (hj : j ∈ P.L) (hk : k ∈ P.T) :
    C.out P i k ≠ P.v j := by
  intro e
  have h₀ : k ∉ active (C.out P i k).val := C.omit_label (C.initial hi hk)
  exact h₀ (e.symm ▸ C.initial hj hk)

theorem out_inj (hi : i ∈ P.L) (hj : j ∈ P.L) (hk : k ∈ P.T) (hl : l ∈ P.T)
    (he : C.out P i k = C.out P j l) : i = j ∧ k = l := by
  have h₀ : i = j := by
    by_contra h
    have he' : i ∈ active (C.out P j l).val := C.keep (C.initial hj hl)
      (mem_active.mpr (P.v_zero hj (P.subset hi) h))
      (fun e => (packet_T.mp hl).2 (e ▸ hi))
    exact C.out_pos hi hk (he.symm ▸ he')
  subst j
  exact ⟨rfl,C.pivot_inj (C.initial hi hk) (C.initial hi hl) he⟩

theorem leaves (h : C.Ready P) (hi : i ∈ P.L)
    (ha : nextTo (C.src P i) a) (he : a ∉ C.indices P) :
    ∃ k ∈ P.T, C.Emits P i k a := by
  obtain ⟨hx,hs,hl⟩ := h i hi
  obtain ⟨k,hk,z,hz⟩ := C.side hx hs hl ha
  rw [P.act _ hi] at hk
  obtain ⟨hne,hu⟩ := packet_erase.mp hk
  refine ⟨k,packet_T.mpr ⟨hu,?_⟩,z,hz⟩
  intro hr
  have ht := C.same_cell hi hr hne
  apply he
  have hm : C.pivot (P.v i) k ∈ C.marked := ht.symm ▸ (h _ hr).1
  exact mem_image.mpr ⟨k,hr,(congrArg C.tag ht.symm).trans (hz.exactTag hm)⟩

end Scene

end RankCompetition.NR01.Odd.Ten
