module

public import RankCompetition.NR01.TransferNineReject
public import RankCompetition.NR01.TransferNineKeys
public import RankCompetition.NR01.TransferNineSweep

/-! Each surviving word has a short certificate. The
certificate gives either a forbidden incidence count or
the sequence of exchanges taking it to the reference list.
The lookup table is only used to find such certificates. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset RankCompetition.NR01.Odd.Slice
open scoped Classical

namespace RankCompetition.NR01.Odd.Nine

def record (t : List (List ℕ)) (x : ℕ) :=
  let row := read t (x%251)
  let d := row%256
  row >>> (8+40*(x%d))

def accept (x r : ℕ) : Bool :=
  if r%256 = 255 then fiveReject x r
  else if r%256 = 254 then tripleReject x r
  else decide (perform r 8 x = read keys (r%256))

def check (t : List (List ℕ)) (m x : ℕ) : Bool :=
  !(x%31 == 30) ||
  (List.range 8).any (fun i => decide (m < (x &&& slot i)%31)) ||
  accept x (record t x)

def Listed (W : Submodule ℝ Vector) (b : Vector) :=
  ∃ e : Equiv.Perm Label, ∃ A ∈ atlas, (family W b e).image code = A.toFinset

variable {W : Submodule ℝ Vector} {b : Vector} (F : NineSlice W b)

include F

lemma listed_of_key {i : ℕ} (h : Mirrors W b (read keys i)) : Listed W b := by
  obtain ⟨e,he⟩ := h
  obtain ⟨v,_⟩ := F.full.cover ∅ (by simp)
  have hn : read keys i ≠ 0 := by
    intro hz
    have hh := he v
    rw [hz] at hh
    simp at hh
  obtain ⟨A,ha,hh⟩ := read_mem hn
  refine ⟨e,A,ha,eq_of_subset_of_card_le ?_ ?_⟩
  · intro j hj
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hj
    obtain ⟨x,rfl⟩ := mem_family.mp hS
    rw [List.mem_toFinset,← fields_test,hh]
    exact he x
  rw [card_image_of_injective _ code_inj,family_size,F.full.size]
  exact A.toFinset_card_le.trans_eq (atlas_order A ha)

lemma listed_of_certificate (e : Equiv.Perm Label) {r : ℕ}
    (ha : accept (word (family W b e)) r = true) : Listed W b := by
  unfold accept at ha
  split at ha
  · exact False.elim (no_five (layer F) e r ha)
  split at ha
  · exact False.elim (no_triple (layer F) e r ha)
  have h : Mirrors W b (word (family W b e)) := mirrors _
  apply listed_of_key F (i := r%256)
  rw [← of_decide_eq_true ha]
  exact h.perform r 8 le_rfl

lemma listed_of_check (e : Equiv.Perm Label) (t : List (List ℕ))
    (hr : Ranked (family W b e))
    (ha : check t (usingLabel (family W b e) 8).card (word (family W b e)) = true) : Listed W b := by
  have hs : (family W b e).card = 30 := (family_size _).trans F.full.size
  rw [check,word_count _ hs.le,hs] at ha
  have he : (List.range 8).any (fun i =>
      decide ((usingLabel (family W b e) 8).card < (word (family W b e) &&& slot i)%31)) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨i,hi,hh⟩ := List.any_eq_true.mp h
    let j : Label := ⟨i,by have := List.mem_range.mp hi;omega⟩
    exact (hr j).not_gt ((usage _ j hs.le) ▸ of_decide_eq_true hh)
  apply listed_of_certificate F e (r := record t _)
  simpa only [he,Bool.false_or,beq_self_eq_true,Bool.not_true] using ha

theorem listed_of_sweep (t : Bool → List (List ℕ))
    (h : ∀ a, visit (check (t a)) ((pool a).map crown) 6 (columns (pool a)) = true) :
    Listed W b := by
  obtain ⟨e,a,L,hr,hl,_,he,hc,hv⟩ := ranked F
  exact listed_of_check F e (t a) hr (by rw [he,hv];exact sweep_all hl hc (h a))

end RankCompetition.NR01.Odd.Nine
