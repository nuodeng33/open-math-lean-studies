module

public import RankCompetition.NR01.TransferTenDrops
public import RankCompetition.NR01.TransferTenSmall
public import RankCompetition.NR01.TransferTenErase

/-! When at most ten cells have been removed, any one of
the available nonseparating tips can be taken last. We
select the tip with largest index to eliminate duplicates. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Ten.Peel
open RankCompetition.NR01.Odd.Slice

open CapGeometry

variable {A B : NineSets} {X Y Z T : Atom}

lemma Together.adjoin (h : Together A) (hs : Simple (insert X A)) (hx : X ∉ A)
    {D : Atom} (hb : Birth A X D) : Together (insert X A) := by
  intro T g hg
  have hflat := hg.sub (hits_mono (subset_insert X A) T)
  have he : ∀ Y ∈ hits (insert X A) T, ∀ Z ∈ hits A T, g Y = g Z := by
    intro Y hy Z hz
    obtain ⟨hY,hT⟩ := mem_hits.mp hy
    rcases mem_insert.mp hY with rfl|hY
    · have hn := (hb.2 T hT).mp ⟨Z,(mem_hits.mp hz).1,(mem_hits.mp hz).2⟩
      obtain ⟨i,hi,hn⟩ := not_subset.mp hn
      obtain ⟨U,hu,hs'⟩ := (hb.2 (Y.erase i) (erase_subset _ _)).mpr
        (fun e => (mem_erase.mp (e hi)).1 rfl)
      have hv : U ∈ insert Y A := mem_insert_of_mem hu
      have hh := (drop_edge (hs.1 _ (mem_insert_self _ _)) (hs.1 _ hv)
        (show Y ≠ U from fun e => hx (e.symm ▸ hu)) (hb.1 hi) hs').1
      have ht : T ⊆ U := fun j hj => hs' (mem_erase.mpr ⟨fun e => hn (e ▸ hj),hT hj⟩)
      exact (hg _ hy U (mem_hits.mpr ⟨hv,ht⟩) hh).trans
        (h T g hflat U (mem_hits.mpr ⟨hu,ht⟩) Z hz)
    exact h T g hflat _ (mem_hits.mpr ⟨hY,hT⟩) Z hz
  intro Y hy Z hz
  rcases mem_insert.mp (mem_hits.mp hz).1 with heq|hZ
  · rcases mem_insert.mp (mem_hits.mp hy).1 with heq'|hY
    · exact congrArg g (heq'.trans heq.symm)
    exact (he Z hz Y (mem_hits.mpr ⟨hY,(mem_hits.mp hy).2⟩)).symm
  exact he Y hy Z (mem_hits.mpr ⟨hZ,(mem_hits.mp hz).2⟩)

lemma Sparse.adjoin (h : Sparse A) (ht : (near (insert X A) X).card ≤ 2) :
    Sparse (insert X A) := by
  intro B hB hb
  by_cases hx : X ∈ B
  · exact ⟨X,hx,(card_le_card (near_le hB _)).trans ht⟩
  exact h B (fun Y hy => (mem_insert.mp (hB hy)).resolve_left (fun e => hx (e ▸ hy))) hb

structure Sound (A : NineSets) : Prop where
  simple : Simple A
  star : Together A
  cycle : Cycles A
  sparse : Sparse A

theorem sound (hn : Narrow A) (hs : Simple A) : Sound A := by
  induction hn with
  | empty =>
    refine ⟨hs,?_,?_,?_⟩
    · intro T _ _ X hX
      simp at hX
    · intro e _ _
      exact ⟨fun _ => 0,fun X hx => False.elim ((notMem_empty X) hx)⟩
    intro B hB hb
    obtain ⟨Y,hy⟩ := hb
    exact False.elim ((notMem_empty Y) (hB hy))
  | @add A X D _ _ hx hb ht ih =>
    have h := ih (hs.sub (subset_insert _ _))
    exact ⟨hs,h.star.adjoin hs hx hb,h.cycle.adjoin h.star hs hx,
      h.sparse.adjoin ((near_birth hs hb).trans ht)⟩

lemma Sound.remove (h : Sound A) (hx : Tip A X) : Sound (A.erase X) :=
  ⟨h.simple.sub (erase_subset _ _),h.star.erase h.simple h.cycle hx,
    h.cycle.erase h.simple hx,h.sparse.sub (erase_subset _ _)⟩

def Last (key : Atom → ℕ) (A : NineSets) (X : Atom) : Prop :=
  Tip A X ∧ ∀ Y, Tip A Y → key Y ≤ key X

inductive Canonical (key : Atom → ℕ) : NineSets → Prop
  | empty : Canonical key ∅
  | add {A : NineSets} {X D : Atom} : Canonical key A → X ∉ A →
      Birth A X D → D.card ≤ 2 → Last key (insert X A) X → Canonical key (insert X A)

theorem canonical (key : Atom → ℕ) (h : Sound A) (hl : A.card ≤ 10) :
    Canonical key A := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl|ha
    · exact .empty
    obtain ⟨Y,hy⟩ := tip_exists h.star.connected h.simple h.sparse ha hl
    let B := A.filter (Tip A)
    obtain ⟨X,hx,hm⟩ := B.exists_max_image key ⟨Y,mem_filter.mpr ⟨hy.1,hy⟩⟩
    obtain ⟨hX,ht⟩ := mem_filter.mp hx
    have hu : Last key A X := ⟨ht,fun U hU => hm U (mem_filter.mpr ⟨hU.1,hU⟩)⟩
    have hb := fresh_of_connected h.star h.simple hX
    have hs := ih _ (erase_ssubset hX) (h.remove ht) ((card_le_card (erase_subset _ _)).trans hl)
    have hv : Last key (insert X (A.erase X)) X := by rw [insert_erase hX];exact hu
    have he := Canonical.add hs (notMem_erase _ _) hb
      ((drops_le h.simple.1 hX).trans ht.2.1) hv
    rwa [insert_erase hX] at he

end RankCompetition.NR01.Odd.Ten.Peel
