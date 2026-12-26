module

public import RankCompetition.NR01.ShadowPerimeterSpan

/-!
# Three consecutive regular supports in a common label set
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Cubic

open Gon

variable {n : ℕ}

open Slice

namespace Perimeter

variable {r d : ℕ} [NeZero n] (F : Perimeter n r d) {i j a b x y : Fin n} {s t : Fin r}

variable {U V : Finset (Fin r)} {p : Fin r}

theorem clean_exists (hi : F.ready i) (hj : F.ready (i+1)) (hk : F.dual.regular i) :
    ∃ U, F.Clean U i := by
  have h0 : (F.A i).card = d := hi.1
  have h1 : (F.A (i+1)).card = d := hj.1
  have hne : ¬F.A (i+1) ⊆ F.A i := by
    intro h
    exact (cyclic_step F.size i).1.symm (F.A_inj
      (eq_of_subset_of_card_le h (by rw [h0,h1])))
  obtain ⟨p,hp,hn⟩ := not_subset.mp hne
  have he : insert p (F.B i) = F.A (i+1) := by
    apply eq_of_subset_of_card_le (insert_subset hp (F.B_right i))
    rw [card_insert_of_notMem (fun e => hn (F.B_left i e)),F.B_size hk,h1]
  refine ⟨insert p (F.A i),by rw [card_insert_of_notMem hn,h0],
    F.mem_block.mpr ⟨hi.1,subset_insert _ _⟩,F.mem_block.mpr ⟨hj.1,?_⟩,hk,hi,hj⟩
  rw [← he]
  exact insert_subset_insert _ (F.B_left i)

def Center (U : Finset (Fin r)) (i : Fin n) :=
  U.card = d+1 ∧ i-1 ∈ F.block U ∧ i ∈ F.block U ∧ i+1 ∈ F.block U

def Turn (i : Fin n) := ∃ U, F.Center U i

theorem duoff (i : Fin n) : F.dual.A i = (F.B i)ᶜ := by
  rw [B,compl_compl]
  rfl

omit [NeZero n] in
theorem entry (hx : x ∈ F.block (insert p (F.A i))) (hi : F.regular i)
    (hne : x ≠ i) : p ∈ F.A x := by
  by_contra hn
  have hsub : F.A x ⊆ F.A i :=
    fun _ h => (mem_insert.mp (F.from_block hx h)).resolve_left (fun e => hn (e ▸ h))
  exact hne (F.A_inj (eq_of_subset_of_card_le hsub
    (by rw [F.in_block hx,show (F.A i).card = d from hi])))

omit [NeZero n] in
theorem pairs_equal (hu : U.card = d+1) (hv : V.card = d+1)
    (hx : x ∈ F.block U) (hx' : x ∈ F.block V)
    (hy : y ∈ F.block U) (hy' : y ∈ F.block V) (hne : y ≠ x) : U = V := by
  obtain ⟨p,hpu,_,he⟩ := F.missing hu hx
  have hU : insert p (F.A x) = U := by rw [he,insert_erase hpu]
  have hpy : p ∈ F.A y := F.entry (by rw [hU];exact hy) (F.in_block hx) hne
  have hsub := insert_subset (F.from_block hy' hpy) (F.from_block hx')
  rw [hU] at hsub
  exact eq_of_subset_of_card_le hsub (by rw [hu,hv])

theorem mark (h : F.Center U i) :
    ∃ p, U = insert p (F.A i) ∧ p ∉ F.A i ∧ p ∈ F.A (i-1) ∧ p ∈ F.A (i+1) := by
  obtain ⟨p,hu,hp,he⟩ := F.missing h.1 h.2.2.1
  have hh : U = insert p (F.A i) := by rw [he,insert_erase hu]
  have hn : i-1 ≠ i := fun e => (cyclic_step F.size i).1
    ((sub_add_cancel i 1).symm.trans (congrArg (· + 1) e))
  exact ⟨p,hh,hp,F.entry (by rw [← hh];exact h.2.1) (F.in_block h.2.2.1) hn,
    F.entry (by rw [← hh];exact h.2.2.2) (F.in_block h.2.2.1) (cyclic_step F.size i).1.symm⟩

theorem isolated_turn (hn : 35 ≤ n) (h : F.Turn i) (h' : F.dual.Turn i) : False := by
  obtain ⟨U,hU⟩ := h
  obtain ⟨V,hV⟩ := h'
  obtain ⟨p,hup,_,hpi,_⟩ := F.mark hU
  obtain ⟨t,_,ht,hpt,hnt⟩ := F.dual.mark hV
  rw [F.duoff,mem_compl,not_not] at ht
  rw [F.duoff,mem_compl] at hpt hnt
  have he : F.A i = insert t (F.B (i-1)) := by
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset (F.B_left i ht) (by simpa using F.B_right (i-1))
    rw [card_insert_of_notMem hpt,F.B_size (F.dual.in_block hV.2.1),F.in_block hU.2.2.1]
  have hsub : F.B (i+1) ⊆ F.A (i-1) := by
    intro k hk
    have h' := F.from_block hU.2.2.2 (F.B_left (i+1) hk)
    rw [hup,he] at h'
    rcases mem_insert.mp h' with rfl|h'
    · exact hpi
    exact F.B_left _ ((mem_insert.mp h').resolve_left (fun e => hnt (e ▸ hk)))
  rcases F.contact.mp hsub with e'|e'
  · have he' := congrArg (· + 1) e'
    rw [sub_add_cancel] at he'
    exact (cyclic_step F.size i).2 he'
  exact Joint.not_four hn i e'

end Perimeter

end RankCompetition.NR01.Odd.Cubic
